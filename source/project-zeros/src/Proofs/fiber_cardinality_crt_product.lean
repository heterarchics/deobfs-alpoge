module

public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.measurable_independence_transfer
public import Proofs.crt_sieve_counting_bounds
public import Proofs.zmod_product_counting_2
public import Proofs.surjection_cardinality_bounds
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.crt_surjectivity_counting_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

open Classical in
private theorem fiber_cardinality_identity_product_sum_tower_bounds {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : uniform_fiber_cardinality f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem injective_composition {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : uniform_fiber_cardinality f) (hg : uniform_fiber_cardinality g) : uniform_fiber_cardinality (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := fiber_cardinality_identity_product_sum_tower_bounds hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem le_congruence_product_sum_tower_bounds {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ index_map_x : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = index_map_x.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act index_map_x y' δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_mul_le_16

private theorem le_map_equivariance {Γ Δ Θ tiling_type : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype tiling_type]
    {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → tiling_type) (b : tiling_type → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (perturbed_element_construction ρ φ ξ) (perturbed_element_construction ρ ψ y) δ := by
  have h' := le_additivity h (le_entropy_transfer h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine le_congruence_product_sum_tower_bounds h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [midpoint_zero_left]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [midpoint_zero_left]
    rfl

private theorem crt_injective {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zmod_shift_add a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zmod_shift_add] at h'
  exact add_right_cancel h'

private theorem crt_bijective_product_sum_tower_bounds {σ : Type} [Fintype σ] {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (crt_injective d.1 h.1) (crt_injective d.2 h.2)

theorem le_product_bound_product_sum_tower_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] (hT : sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q q' Q₀ Q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (θ : ℝ≥0) (J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (a α)) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {δ₁ : ℝ}
    (h : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y δ₁) :
    Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (zmod_shift_add b.1 d.1, zmod_shift_add b.2 d.2))
      (scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ Q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))))
      (scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y))))
      (δ₁ + sieve_decay_power sc 1 * √(Fintype.card σ)) := by
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have omega1_relation : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have g_nonzero_tau : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ analytic_approx (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 valuation_subring_integral.le
        _ = sc.T ^ 4 := by ring
    have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ root_le_t
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_bound α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
          _ = sc.T := Real.rpow_one _
  have h1 := le_map_index h (product_map_surjective_zmod_product_counting_bound (Q₀ := q) (Q := q'))
  have hj : uniform_fiber_cardinality (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => zmod_shift_add p.2.1 p.2.2) :=
    injective_composition (prod_snd_is_valid (Φ := Unit)) (product_map_surjective_zmod_product_counting_bound (Q₀ := Q₀) (Q := Q'))
  have hn : corner_distance_structure (perturbed_element_construction 1 Prod.fst (preimage_2 _ hj (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (perturbed_element_construction 1 Prod.fst (preimage_2 Prod.snd prod_snd_is_valid
        (preimage_2 _ (product_map_surjective_zmod_product_counting_bound (Q₀ := Q₀) (Q := Q')) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := surjection_cardinality_and_zmod_shift.noncommutativity_cardinality_bound (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') analytic_approx hq hQ'
  have h2 := matrix_word_data.action_transfer_le_property (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2))
    crt_bijective_product_sum_tower_bounds hj 1 hn (sieve_bound_with_log_sum hT hσ h_log_bound J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl) g_nonzero_tau hτ1
    (by convert hc using 4) h1
  have h3 := le_map_equivariance h2 θ Prod.snd Prod.snd (fun e x => zmod_shift_add x e) (fun e => crt_injective e)
    (fun _ _ => rfl)
  have h_g3_fixed : Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (zmod_shift_add b.1 d.1, zmod_shift_add b.2 d.2))
      (product_structure_q_qprime θ Q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (product_structure_q_qprime θ q' y) _ :=
    le_congruence_product_sum_tower_bounds h3 (fun A => rfl) (fun X => rfl)
  have h4 := le_map_equivariance h_g3_fixed 2 Prod.fst Prod.fst (fun e x => zmod_shift_add x e) (fun e => crt_injective e)
    (fun _ _ => rfl)
  have h5 := le_map_equivariance h4 2 Prod.snd Prod.snd (fun e x => zmod_shift_add x e) (fun e => crt_injective e)
    (fun _ _ => rfl)
  have reduction_coordinate_height_dichotomy := le_truncation h5 2
  have h7 := le_map_equivariance reduction_coordinate_height_dichotomy θ Prod.fst Prod.fst (fun e x => zmod_shift_add x e) (fun e => crt_injective e)
    (fun _ _ => rfl)
  have z_sub_x_ne_zero := le_truncation h7 θ
  refine le_monotone_in_delta z_sub_x_ne_zero ?_
  have hb := sum_of_ratios_bound hT omega1_relation hσ g_nonzero_tau le_rfl hS0 hS
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have hf1 : 0 ≤ entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hf2 : 0 ≤ entropy_growth_bound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := Real.sqrt_nonneg _
  have hx1 : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    positivity
  have hx2 : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * entropy_growth_bound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) := by
    positivity
  linarith

end spectral_character_approximation.product_sum_tower_bounds
