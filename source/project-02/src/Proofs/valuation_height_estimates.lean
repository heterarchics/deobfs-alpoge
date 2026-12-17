import Proofs.valuation_linear_independence
import Proofs.valuation_log_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

theorem bounded_commutator_decomposition (d_is_integral : dvr_residue_field_finite) (h_sigma_eval_sub : norm_degree_bound) : holds_for_all_nontrivial_derivations fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O]
    (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (N : ℕ → ℕ), degree_d_covering O d B θ → bounded_evaluation_data_exists O d B θ μ →
    (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧ ∀ φ, is_wth_power_form d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ (m : Fin (N 32) → ℕ) (G : ∀ w, Fin (N w) → K) (G' : Fin (N 32) → K), μ ≤ ∑ j, m j ∧
      (∀ w ≥ 2, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w (G w)) ∧ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ 32 G' ∧ ∀ i i' l, ∃ y : Fin (N 32) → O,
        (G 7 i * d (G 7 i') - G 7 i' * d (G 7 i)) * G 17 l = ∑ j, (y j : F) • G' j ∧ ∀ j, y j ∈ maximalIdeal O ^ m j := by
  intro F K _ _ _ _ h_le_hi O d hO hd _ n B θ μ N hA ⟨k, _, ν, M, ev, m, ρ, φ, g, h, h1, h2, h3, h4⟩ he
  have index_three : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := kahler_span d_is_integral h_sigma_eval_sub F K h_le_hi O d hO hd n B θ hA w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, scheme_prop_o_instance.single_element_div_in_ball O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G f index_three using index_three
  have st : ∀ (w M' : ℕ) (φ' : Fin M' → K) (g' : Fin M' → ∀ i, B i), (∀ j, is_wth_power_form d w (φ' j)) →
      (∀ j i, (g' j i : K) = φ' j / θ i ^ w) → (LinearIndependent k fun p j => ev p (g' j)) →
      LinearIndependent k fun p j => ev p (f (w + 2) j) := fun w M' φ' g' r1 r2 real_inequality_convexity =>
    h.borel_step h3 real_inequality_convexity fun i l => ((index_three _ (by omega)).1.pad_with_one (index_three _ (by omega)).2 ((h1 i).mul (r1 l)) (by ring) _ fun k => by
      rw [Pi.mul_apply, Subalgebra.coe_mul, h2, r2, div_mul_div_comm, ← pow_add]).imp fun _ h => h.2
  have ind : ∀ e, LinearIndependent k fun p j => ev p (f (2 * e + 2 + 2) j) := fun e => by
    induction e with
    | zero => exact st 2 _ _ _ h1 h2 h3
    | succ e ih => exact st (2 * e + 2 + 2) _ _ _ (index_three _ (by omega)).1.rescale_domain (index_three _ (by omega)).2 ih
  obtain ⟨γ, h_gamma_lt, h_intro_113⟩ := h.bool_injection (g := f 32) (ind 14)
  have hν : ν ≤ N 32 := by simpa using (ind 14).fintype_card_le_finrank
  have c1 := scheme_prop_o_instance.invertible_matrix_preserves_property_valuation_subring_hensel O d B θ (index_three 32 (by omega)).1 γ h_gamma_lt
  refine ⟨fun j => if h : j < ν then m ⟨j, h⟩ else 0, G, _, h4.trans ?_, fun w hw => (index_three w hw).1, c1, fun i i' l => ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hν))))
    simp
  let δ : Fin (N 7) → ∀ i, B i := fun j k => ⟨_, (hA.1 k).upper_range_set_is_closed _ (f 7 j k).2⟩
  have hδ : ∀ j, δ j ∈ derivative_product O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f 7 j k).2, rfl⟩
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := index_three 7 (by omega)
  obtain ⟨card_le_two_pow_threshold, complex_expression_le_bound⟩ := index_three 17 (by omega)
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := c1.pad_with_one (fun j => val_sum_on_A (index_three 32 (by omega)).2 (γ j))
    (((exponential_size_bound.rescale_domain i).bracket_expression (exponential_size_bound.rescale_domain i')).mul (card_le_two_pow_threshold.rescale_domain l)) rfl ((f 7 i * δ i' - f 7 i' * δ i) * f 17 l) fun k => by
      have t0 := (hA.1 k).ne
      have u : ∀ j, G 7 j = f 7 j k * θ k ^ 7 := fun j => by rw [product_le_exponential, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
      simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, complex_expression_le_bound, u, derivation_product_identity, δ]
      field_simp
      ring
  refine ⟨y, parameter_y_at_least_one, fun j => ?_⟩
  dsimp only
  split_ifs with hj
  · exact h_intro_113 y j hj (y2 ▸ Ideal.mul_mem_right _ _ (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · simp

section

variable {v : AbsoluteValue dual_algebraic_closure_Q ℝ} (frame_derivative_formula : IsNonarchimedean v) {ι : Type} [Fintype ι]
include frame_derivative_formula

theorem abs_sum_mul_le_card_mul (a : ι → dual_algebraic_closure_Q) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, v (a i) ≤ t) : v (∑ i, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (frame_derivative_formula a b).trans (max_le ha hb)) (by simpa) fun i _ => h i

theorem determinant_bound_by_entry_bound_dichotomy_good_bound [DecidableEq ι] (γ : Matrix ι ι dual_algebraic_closure_Q) (c : ι → ℝ) (h : ∀ i j, v (γ i j) ≤ c j) : v γ.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply']
  refine abs_sum_mul_le_card_mul frame_derivative_formula _ (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ => ?_
  rcases Int.units_eq_one_or σ.sign with e | e <;>
    simpa [e, map_prod] using Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ => h (σ j) j

end

theorem valuation_ring_height_estimate (d_is_integral : dvr_residue_field_finite) (h_sigma_eval_sub : norm_degree_bound) (h_subalgebra_le : frame_span_and_basis_condition) (cover_by_balls_2 : frame_divisibility_bound) :
    holds_for_all_frame_extensions fun {F _ K} _ _ _ _ _ _ _ _ X d => ∀ (l : FinitePlace F) (O : ValuationSubring F)
      [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (q : F) (v : AbsoluteValue dual_algebraic_closure_Q ℝ), O ≠ ⊤ → d ≠ 0 →
      2 ≤ genus_2 dual_algebraic_closure_Q K → (∀ a, a ∈ O ↔ l a ≤ 1) → main_approximation_theorem.weighted_homogeneous_support_condition v l → q ≠ 0 → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
      degree_d_covering O d B θ → bounded_evaluation_data_exists O d B θ μ → basis_change_with_det_bound (genus_2 dual_algebraic_closure_Q K) v X (-(μ * Real.log (v (up q)))) := by
  intro F K₀ _ _ _ _ h_le_hi K _ _ _ _ _ _ _ _ X d hadj hx hD l O _ n B θ μ q v hT hd hg hO frame_derivative_formula q0 q_bracket_bound hq hA hN a U ha
  have hR := h_subalgebra_le F K₀ h_le_hi K X d hadj hx hD
  obtain ⟨m, G, G', hm, hG, hG', hw⟩ := bounded_commutator_decomposition d_is_integral h_sigma_eval_sub F K₀ h_le_hi O d hT hd n B θ μ _ hA hN fun w hw => (hR w).2.2 hw hg
  have h_val_psi_iff : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (frame_derivative_formula.entry_le_one a).trans (hO a).symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p1 : v (up (π : F)) ≤ v (up q) := (frame_derivative_formula.instance_size_le_iff _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
    (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
      (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
  have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    push_cast
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) ((h_val_psi_iff b).2 b.2)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
  have smul_2 : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have int : ∀ w : ℕ, 2 ≤ w → ∀ φ ∈ X.R w 0,
      (∀ V : ValuationSubring K, valuation_subring_iff_abs_val_le_one V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) →
      ∃ x : Fin _ → dual_algebraic_closure_Q, φ = ∑ j, x j • algebraMap K₀ K (G w j) ∧ ∀ j, v (x j) ≤ 1 := fun w hw φ h1 h2 => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact ⟨0, by simp, by simp⟩
    rw [(hR w).1, show {φ | is_wth_power_form d w φ} = (Submodule.span F (Set.range (G w)) : Set K₀) from Set.ext (hG w hw).2.1,
      scheme_prop_o_instance.span_algebraMap_composition] at h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1 h1
    refine ⟨x, rfl, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨j, Finset.mem_univ j⟩
    refine (hi j (Finset.mem_univ j)).trans ?_
    rcases eq_or_ne (x i) 0 with e | e
    · simp [e]
    obtain ⟨V, hV, h3⟩ := cover_by_balls_2 F K₀ h_le_hi K X d hadj hx hD O n B θ hT hA.1 w _ _ (hG w hw) v h_val_psi_iff (fun j => (x i)⁻¹ * x j) U
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j (Finset.mem_univ j)) (v.nonneg _))
      ⟨i, by rw [inv_mul_cancel₀ e, map_one]⟩
    obtain ⟨c, hc, u, hu, h4⟩ := h2 V hV
    refine (hV _).1 ?_
    convert mul_mem hc (h3 u hu) using 1
    simp only [mul_smul, ← Finset.smul_sum, Function.comp_apply] at h0 h4 ⊢
    rw [← mul_div_assoc, ← h4, Algebra.smul_def, map_inv₀]
    field_simp
  choose y parameter_y_at_least_one y2 using hw
  choose x x1 C0prime_lower_bound using fun i => int 7 (by omega) _ (ha i).1.1 (ha i).1.2
  choose x' n0_cubed_le_n delta_le_v0_times_2T using fun i => int 7 (by omega) _ (ha i).2.1.1 (ha i).2.1.2
  choose z derivation_pair_in_closure total_scale using fun i => int 17 (by omega) _ (ha i).2.2.1 (ha i).2.2.2
  refine ⟨fun j => algebraMap K₀ K (G' j), fun i j => ∑ α, ∑ β, ∑ ζ, x i α * x' i β * z i ζ * up (y α β ζ j : F),
    fun j => ⟨?_, fun V hV => ?_⟩, fun i => ?_, ?_⟩
  · exact (hR 32).1.ge (Submodule.subset_span ⟨_, hG'.rescale_domain j, rfl⟩)
  · obtain ⟨i, hi⟩ := hA.2 (V.comap (algebraMap K₀ K)) fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K, hV, h_val_psi_iff]
    obtain ⟨c, hc, u, hθ⟩ := (hA.1 i).log _ hi
    refine ⟨_, mul_mem (hi (scheme_prop_o_instance.single_element_div_in_ball O d B θ hG' j i)) (pow_mem hc 32), algebraMap K₀ K u, ?_⟩
    simp only [hD, ← map_div₀, ← map_pow, ← map_mul]
    rw [mul_assoc, ← mul_pow, ← hθ, div_mul_cancel₀ _ (pow_ne_zero _ (hA.1 i).ne)]
  · have h_zero_set_cover := fun α β ζ => congrArg (algebraMap K₀ K) (parameter_y_at_least_one α β ζ)
    simp only [map_mul, map_sub, ← hD, map_sum, smul_2] at h_zero_set_cover
    simp only [Finset.sum_smul, mul_smul _ (up _)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (dim (genus_2 dual_algebraic_closure_Q K) 32)))), ← Finset.smul_sum, ← h_zero_set_cover]
    rw [bracket_expression, x1, n0_cubed_le_n, derivation_pair_in_closure, mul_comm (∑ j, x' i j • _)]
    simp only [map_sum, Derivation.map_smul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    simp only [Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · have pm_identity : 0 < v (up q) := v.pos ((map_ne_zero _).2 q0)
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log pm_identity]
    refine inv_mul_le_one_of_le₀ ((determinant_bound_by_entry_bound_dichotomy_good_bound frame_derivative_formula.1 _ (fun j => v (up q) ^ m j) fun i j => ?_).trans ?_) (by positivity)
    · refine abs_sum_mul_le_card_mul frame_derivative_formula.1 _ (by positivity) fun α => abs_sum_mul_le_card_mul frame_derivative_formula.1 _ (by positivity) fun β =>
        abs_sum_mul_le_card_mul frame_derivative_formula.1 _ (by positivity) fun ζ => ?_
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (mul_le_one₀ (mul_le_one₀ (C0prime_lower_bound i α) (v.nonneg _) (delta_le_v0_times_2T i β)) (v.nonneg _)
        (total_scale i ζ))).trans (p2 _ _ (y2 α β ζ j))
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one pm_identity.le ((frame_derivative_formula.uniformizer_valuation_lt_one q).2 q_bracket_bound).le hm

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
