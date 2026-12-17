import Proofs.dvr_approximation_property
import Proofs.hensel_lemma_valuation_subring

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : Derivation F K K}

theorem derivation_common_divisor (d : Derivation F K K) (W : ValuationSubring K) {z z' : K} (hz : z ∈ W) (hz' : z' ∈ W) :
    ∃ y ∈ W, ∃ u ∈ W, ∃ u' ∈ W, d z = u * d y ∧ d z' = u' * d y := by
  by_cases h : d z = 0
  · exact ⟨z', hz', 0, zero_mem _, 1, one_mem _, by simp [h], by simp⟩
  by_cases h' : d z' = 0
  · exact ⟨z, hz, 1, one_mem _, 0, zero_mem _, by simp, by simp [h']⟩
  rcases W.mem_or_inv_mem (d z / d z') with e | e
  · exact ⟨z', hz', _, e, 1, one_mem _, by field_simp, by simp⟩
  · exact ⟨z, hz, 1, one_mem _, _, e, by simp, by field_simp⟩

theorem derivation_product_identity (d : Derivation F K K) (f g τ : K) : f * τ * d (g * τ) - g * τ * d (f * τ) = τ ^ 2 * (f * d g - g * d f) := by
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem is_wth_power_form.mul {w w' : ℕ} {φ ψ : K} (h : is_wth_power_form d w φ) (h' : is_wth_power_form d w' ψ) : is_wth_power_form d (w + w') (φ * ψ) := fun W hW => by
  obtain ⟨z, hz, c, hc, rfl⟩ := h W hW
  obtain ⟨z', hz', c', hc', rfl⟩ := h' W hW
  obtain ⟨y, hy, u, hu, u', hu', e, e'⟩ := derivation_common_divisor d W hz hz'
  exact ⟨y, hy, _, mul_mem (mul_mem hc (pow_mem hu w)) (mul_mem hc' (pow_mem hu' w')), by rw [e, e']; ring⟩

theorem is_wth_power_form.bracket_expression {w : ℕ} {φ ψ : K} (h : is_wth_power_form d w φ) (h' : is_wth_power_form d w ψ) : is_wth_power_form d (2 * w + 1) (φ * d ψ - ψ * d φ) :=
  fun W hW => by
  obtain ⟨z, hz, c, hc, rfl⟩ := h W hW
  obtain ⟨z', hz', c', hc', rfl⟩ := h' W hW
  obtain ⟨y, hy, u, hu, u', hu', e, e'⟩ := derivation_common_divisor d W hz hz'
  have f1 := mul_mem hc (pow_mem hu w)
  have f2 := mul_mem hc' (pow_mem hu' w)
  obtain ⟨y', hy', a, ha, a', ha', e1, e2⟩ := derivation_common_divisor d W f1 f2
  obtain ⟨x, hx, b, hb, b', hb', eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve⟩ := derivation_common_divisor d W hy hy'
  refine ⟨x, hx, _, mul_mem (mul_mem (pow_mem hb (2 * w)) hb') (sub_mem (mul_mem f1 ha') (mul_mem f2 ha)), ?_⟩
  rw [e, e', mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, derivation_product_identity, e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve]
  ring

variable {O : ValuationSubring F} {n : ℕ} {B : Fin n → Subalgebra O K} {θ : Fin n → K} {w N : ℕ} {G : Fin N → K}

theorem val_sum_on_A {g : Fin N → ∀ i, B i} (hg : ∀ k i, (g k i : K) = G k / θ i ^ w) (x : Fin N → O) (i : Fin n) :
    ((∑ k, x k • g k) i : K) = (∑ k, (x k : F) • G k) / θ i ^ w := by
  simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_smul, hg, Finset.sum_div,
    smul_div_assoc]
  rfl

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.rescale_domain (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G) (j : Fin N) : is_wth_power_form d w (G j) := (h.2.1 _).2 (Submodule.subset_span ⟨j, rfl⟩)

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.pad_with_one (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G) {g : Fin N → ∀ i, B i} (hg : ∀ k i, (g k i : K) = G k / θ i ^ w) {w' : ℕ}
    {φ : K} (h1 : is_wth_power_form d w' φ) (e : w' = w) (f : ∀ i, B i) (h2 : ∀ i, (f i : K) = φ / θ i ^ w') :
    ∃ y : Fin N → O, φ = ∑ j, (y j : F) • G j ∧ f = ∑ j, y j • g j := by
  subst e
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 ((h.2.1 φ).1 h1)
  exact ⟨fun j => ⟨a j, (h.2.2 a).2 (fun i => h2 i ▸ (f i).2) j⟩, rfl, funext fun i => Subtype.ext
    (by rw [val_sum_on_A hg, h2])⟩

end

theorem scheme_implication_chain_scheme_theoretic_main_2 : padic_integrality → eigenbasis_span_condition → linear_independence_bound_property_scheme_theoretic_main := by
  intro hL hA F K _ _ _ _ h_le_hi O d hO hd _ n B θ ch s N ⟨a1, a2, P, _, ev, m, h, frame_derivative_formula⟩ he
  have pi : ∀ {ν N : ℕ} {p : Fin ν → P} {g : Fin N → ∀ i, B i}, (LinearIndependent (AlgebraicClosure (ResidueField O))
    fun j k => ev (p j) (g k)) → Function.Injective p := fun hl _ _ e => hl.injective (by simp only [e])
  have mk_valuation_data_entropy_decomposition_determinant : atlas_condition O d B θ ch (Nat.card P) := ⟨a1, a2, fun x hx => by
    obtain ⟨ν, p, p1, γ, h_gamma_lt, h_intro_113⟩ := h.objective_function hA fun k i => ⟨x k i, hx k i⟩
    refine ⟨γ (Fin.last _), by_contra fun hu => (mem_maximalIdeal _).1 ?_ h_gamma_lt, ?_⟩
    · rw [Matrix.det_succ_row γ (Fin.last _)]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ fun h => hu ⟨k, h⟩)
    · convert frame_derivative_formula _ (h_intro_113 (Fin.last _) (by simpa using Nat.card_le_card_of_injective p (pi p1))) using 1
      exact funext fun i => by simp⟩
  have index_three : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := hL F K h_le_hi O d hO hd n _ B θ ch mk_valuation_data_entropy_decomposition_determinant w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, scheme_prop_o_instance.single_element_div_in_ball O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G₀ g₀ index_three using index_three
  obtain ⟨ν, p, p1, γ₂, p2, two_pow_le_ack_three⟩ := h.objective_function hA (g₀ 2)
  have ind : ∀ e, LinearIndependent (AlgebraicClosure (ResidueField O)) fun j k => ev (p j) (g₀ (2 * e + 2) k) :=
    fun e => by
      induction e with
      | zero => exact p1
      | succ e ih =>
        refine h.borel_step p1 ih fun i l => ((index_three _ (by omega)).1.pad_with_one (index_three _ (by omega)).2
          (((index_three 2 le_rfl).1.rescale_domain i).mul ((index_three _ (by omega)).1.rescale_domain l)) (by ring) _ fun k => ?_).imp fun _ h => h.2
        rw [Pi.mul_apply, Subalgebra.coe_mul, (index_three 2 le_rfl).2, (index_three _ (by omega)).2, div_mul_div_comm, ← pow_add]
  have exponential_size_bound : ∀ w, ∃ γ : Matrix (Fin (N w)) (Fin (N w)) O, IsUnit γ.det ∧
      (w = 2 → ∀ j : Fin (N w), ν ≤ j → ∀ p, ev p (∑ k, γ j k • g₀ w k) = 0) ∧ ∀ e, w = 2 * (e + 1) + 2 →
        ∀ (y : Fin (N w) → O) (j : Fin (N w)) (hj : j < ν), (∑ i, y i • ∑ k, γ i k • g₀ w k ∈ derivative_product O d B θ →
          y j ∈ maximalIdeal O ^ m (p ⟨j, hj⟩)) ∧
          ((∀ p, ev p (∑ i, y i • ∑ k, γ i k • g₀ w k) = 0) → y j ∈ maximalIdeal O) := fun w => by
    by_cases hw : ∃ e, w = 2 * (e + 1) + 2
    · obtain ⟨e, rfl⟩ := hw
      obtain ⟨γ, h_gamma_lt, h_intro_113⟩ := h.bool_injection (ind (e + 1))
      exact ⟨γ, h_gamma_lt, fun h => by omega, fun _ _ => h_intro_113⟩
    rcases eq_or_ne w 2 with rfl | h2
    exacts [⟨γ₂, p2, fun _ => two_pow_le_ack_three, fun e h => absurd ⟨e, h⟩ hw⟩, ⟨1, by simp, fun h => absurd h h2, fun e h => absurd ⟨e, h⟩ hw⟩]
  choose γ h_gamma_lt h_intro_113 h_size_bound_7 using exponential_size_bound
  have c1 := fun w hw => scheme_prop_o_instance.invertible_matrix_preserves_property_valuation_subring_hensel O d B θ (index_three w hw).1 (γ w) (h_gamma_lt w)
  have c2 := fun w hw j => val_sum_on_A (index_three w hw).2 (γ w j)
  refine ⟨ν, fun j => if h : j < ν then m (p ⟨j, h⟩) else 1, _, by simpa using p1.fintype_card_le_finrank, fun j => ?_, ?_,
    c1, fun j hj => ?_, fun n₀ n₁ h₀ h₁ ⟨e, he⟩ => ⟨fun i i' l => ?_, fun i l => ?_⟩⟩
  · dsimp only
    split_ifs
    exacts [h.pos _, one_pos]
  · simpa [Finset.sum_range] using h.count (Finset.univ.map ⟨p, pi p1⟩)
  · simpa only [c2 2 le_rfl] using frame_derivative_formula _ (h_intro_113 2 rfl j hj)
  · obtain ⟨f, hf⟩ : ∃ f : Fin (N n₀) → ∀ i, B i, f = fun j => ∑ k, γ n₀ j k • g₀ n₀ k := ⟨_, rfl⟩
    let δ : Fin (N n₀) → ∀ i, B i := fun j k => ⟨_, (a1 k).upper_range_set_is_closed _ (f j k).2⟩
    have hδ : ∀ j, δ j ∈ derivative_product O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f j k).2, rfl⟩
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := (c1 (2 * n₀ + n₁ + 1) (by omega)).pad_with_one (c2 _ (by omega))
      ((((c1 _ h₀).rescale_domain i).bracket_expression ((c1 _ h₀).rescale_domain i')).mul ((c1 _ h₁).rescale_domain l)) (by ring)
      ((f i * δ i' - f i' * δ i) * ∑ k, γ n₁ l k • g₀ n₁ k) fun k => by
        have t0 := (a1 k).ne
        have u : ∀ j, ∑ x, (γ n₀ j x : F) • G₀ n₀ x = f j k * θ k ^ n₀ := fun j => by
          rw [hf, c2 _ h₀, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
        simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, c2 _ h₁, u, derivation_product_identity, δ]
        field_simp
        ring
    refine ⟨y, parameter_y_at_least_one, fun j hj => ?_⟩
    simp only [dif_pos hj]
    exact (h_size_bound_7 _ (n₀ + e - 1) (by omega) y j hj).1 (y2 ▸ Ideal.mul_mem_right _ _
      (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · obtain ⟨y, parameter_y_at_least_one, y2⟩ := (c1 (2 * n₀ + n₁ + 1) (by omega)).pad_with_one (c2 _ (by omega))
      (((c1 2 le_rfl).rescale_domain i).mul ((c1 (2 * n₀ + n₁ - 1) (by omega)).rescale_domain l)) (by omega)
      ((∑ k, γ 2 i k • g₀ 2 k) * ∑ k, γ _ l k • g₀ _ k) fun k => by
        rw [Pi.mul_apply, Subalgebra.coe_mul, c2 2 le_rfl, c2 _ (by omega), div_mul_div_comm, ← pow_add]
    exact ⟨y, parameter_y_at_least_one, fun j hi hj => (h_size_bound_7 _ (n₀ + e - 1) (by omega) y j hj).2 fun p => by
      rw [← y2, map_mul, h_intro_113 2 rfl i hi, zero_mul]⟩

end bounded_height_framework.scheme_height_bounds.Scheme
