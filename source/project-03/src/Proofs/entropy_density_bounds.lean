module
public import Proofs.concentration_inequality
public import Proofs.measure_tail_bound
public import Proofs.product_measure_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.product_measure_concentration
open Finset Real entropy_sumset_definitions conditional_expectation_and_entropy_decomposition
open scoped Classical

variable {Ω Ω₁ Ω₂ α β γ δ : Type}

private lemma measure_nonneg_entropy_measure_bound (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma measure_mono_entropy_measure_bound (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma measure_subadditive (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.measure_of_event G ≤ μ.measure_of_event E + μ.measure_of_event F := by
  rw [← conditional_entropy_decomposition.measure_split_by_event_conditional_entropy_decomposition μ E G]
  exact add_le_add (measure_mono_entropy_measure_bound μ hμ fun ω h' => h'.1)
    (measure_mono_entropy_measure_bound μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)

private lemma measure_complement_nonpos_implies_one (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) (h : μ.measure_of_event (fun ω => ¬ E ω) ≤ 0) :
    μ.measure_of_event E = 1 := by
  have h0 : 0 ≤ μ.measure_of_event (fun ω => ¬ E ω) := measure_nonneg_entropy_measure_bound μ hμ _
  have hs : μ.measure_of_event E + μ.measure_of_event (fun ω => ¬ E ω) = 1 := by
    unfold finitely_supported_weighted_measure.measure_of_event
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith

private lemma conditional_entropy_bound_entropy_density_shifted_bounds (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω → ℤ) (c : Ω → δ)
    (h_norm_inequality : ∀ l, 2 * μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.measure_of_event fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.measure_of_event (fun ω => c ω = l) *
      entropy_like_function (μ.measure_of_event (fun ω => c ω = l ∧ E ω) / μ.measure_of_event (fun ω => c ω = l))) / 2 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals B c := by
  refine le_trans ?_ (conditional_entropy_decomposition.conditional_entropy_sum_bound μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (measure_mono_entropy_measure_bound μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (h_norm_inequality l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := measure_nonneg_entropy_measure_bound μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply conditional_entropy_decomposition.monotone_on_unit_interval
  · exact div_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) hm
  · exact div_le_div_of_nonneg_right (measure_mono_entropy_measure_bound μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (measure_mono_entropy_measure_bound μ hμ fun ω h => h.2) hm

def shifted_density_bound (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : finitely_supported_weighted_measure Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.is_probability_measure_entropy_mutual_information_fundamentals →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.measure_of_event (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.measure_of_event (fun ω => A (c ω) (Z ω)) * μ.measure_of_event (fun ω => B (V ω))) →
    μ.y_determines_x W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.measure_of_event fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) c < μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) W) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.measure_of_event (fun ω => V ω < -(r : ℤ)) ≤ θ →
      μ.measure_of_event (fun ω => (r : ℤ) < V ω) ≤ θ →
    conditional_expectation_def μ Z c (4 * R) ≤ (conditional_expectation_def μ Z c R + μ.measure_of_event (fun ω => (R : ℤ) < V ω)) / 32

def base_density_bound (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : finitely_supported_weighted_measure Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.is_probability_measure_entropy_mutual_information_fundamentals →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.measure_of_event (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.measure_of_event (fun ω => A (c ω) (Z ω)) * μ.measure_of_event (fun ω => B (V ω))) →
    μ.y_determines_x W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.measure_of_event fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) c < μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) W) →
    μ.measure_of_event (fun ω => V ω < 0) ≤ θ → μ.measure_of_event (fun ω => 0 < V ω) ≤ θ →
    conditional_expectation_def μ Z c 0 ≤ (conditional_expectation_def μ Z c 0 + μ.measure_of_event (fun ω => 0 < V ω)) / 32

theorem existence_theta_shifted (f_is_additive : entropy_axioms) (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ shifted_density_bound ε θ := by
  obtain ⟨θ, hθ, h_log_bound, hS⟩ := concentration_inequality.concentration_inequality_main f_is_additive ε hε epsilon_minus_one_mem
  refine ⟨θ, hθ, h_log_bound, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind det_bound_divisibility h_norm_inequality hnc r R hR hrR hneg hpos
  set T := conditional_expectation_def μ Z c (4 * R) with newton_map
  set A := conditional_expectation_def μ Z c R with set_a_def
  set w := μ.measure_of_event (fun ω => (R : ℤ) < V ω) with h_w_def
  have hA : 0 ≤ A := conditional_expectation_nonneg μ hμ Z c R
  have hw : 0 ≤ w := measure_nonneg_entropy_measure_bound μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_unit_modulation : ∀ j ∈ range R,
      ε * T / 2 < μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have ideal_restriction_norm_bound : T / 2 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      conditional_entropy_bound_entropy_density_shifted_bounds μ hμ Z c h_norm_inequality (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left ideal_restriction_norm_bound hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind det_bound_divisibility r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have h_psi_sub_deriv := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) h_unit_modulation
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_psi_sub_deriv
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have bound_monotone_exponent : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_diag_im_lower_bound : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith

theorem existence_theta_base (f_is_additive : entropy_axioms) (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ base_density_bound ε θ := by
  obtain ⟨θ, hθ, h_log_bound, hS⟩ := measure_basic_tail_bound.conditional_independence_tail_bound f_is_additive ε hε epsilon_minus_one_mem
  refine ⟨θ, hθ, h_log_bound, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind det_bound_divisibility h_norm_inequality hnc hneg hpos
  set T := conditional_expectation_def μ Z c 0 with newton_map
  set w := μ.measure_of_event (fun ω => 0 < V ω) with h_w_def
  have hA : 0 ≤ T := conditional_expectation_nonneg μ hμ Z c 0
  have hw : 0 ≤ w := measure_nonneg_entropy_measure_bound μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have ideal_restriction_norm_bound : T / 2 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    conditional_entropy_bound_entropy_density_shifted_bounds μ hμ Z c h_norm_inequality (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have h_unit_modulation : ε * T / 2 < μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left ideal_restriction_norm_bound hε.le
      linarith
  have h_c_prime : (∑ l ∈ μ.supp.image c, μ.measure_of_event (fun ω => c ω = l) *
      entropy_like_function (μ.measure_of_event (fun ω => c ω = l ∧ 0 < Z ω) / μ.measure_of_event (fun ω => c ω = l))) = T := by
    rw [newton_map]
    unfold conditional_expectation_def
    simp only [Int.cast_pos]
  have bound_monotone_exponent := hS μ Z V c W hμ hind det_bound_divisibility hneg hpos (ε * T / 16) (by positivity)
  rw [h_c_prime] at bound_monotone_exponent
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_diag_im_lower_bound : 0 < ε * T := by positivity
  linarith

private lemma sign_bound_abs {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'

private lemma symmetric_count_decomposition (μ : finitely_supported_weighted_measure Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    conditional_entropy_sum μ X lam t =
      conditional_expectation_def μ (fun ω => 1 * X ω) lam t + conditional_expectation_def μ (fun ω => -1 * X ω) lam t := by
  unfold conditional_entropy_sum
  rw [Finset.sum_pair (by norm_num)]
  rfl

private lemma product_measure_tail_bound (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.finset_prod_x μ₂).measure_of_event (fun ω => s * X ω.1 < -t) ≤ tail_measure_sum μ₁ μ₂ X Y t ∧
      (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => t < s * X ω.1) ≤ tail_measure_sum μ₁ μ₂ X Y t) ∧
    ((μ₁.finset_prod_x μ₂).measure_of_event (fun ω => s * Y ω.2 < -t) ≤ tail_measure_sum μ₁ μ₂ X Y t ∧
      (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => t < s * Y ω.2) ≤ tail_measure_sum μ₁ μ₂ X Y t) := by
  rw [product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => s * X x < -t), product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => t < s * X x),
    product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => s * Y y < -t), product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := measure_nonneg_entropy_measure_bound μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := measure_nonneg_entropy_measure_bound μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := measure_mono_entropy_measure_bound μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => sign_bound_abs hs (Or.inr h)
  have x₂ := measure_mono_entropy_measure_bound μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => sign_bound_abs hs (Or.inl h)
  have y₁ := measure_mono_entropy_measure_bound μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => sign_bound_abs hs (Or.inr h)
  have y₂ := measure_mono_entropy_measure_bound μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => sign_bound_abs hs (Or.inl h)
  unfold tail_measure_sum
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma product_independence_X (ε : ℝ) (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : sumset_balance_condition ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => B (s * Y ω.2))) ∧
    (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.finset_prod_x μ₂).measure_of_event fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' h_omega_ge_half h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [product_multiplicativity_entropy_decomposition_determinant.prod_measure_of_pair_event μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' h_omega_ge_half h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [product_multiplicativity_entropy_decomposition_determinant.prod_covariance_fst μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ

private lemma product_independence_Y (ε : ℝ) (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : sumset_balance_condition ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => B (s * X ω.1))) ∧
    (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.finset_prod_x μ₂).measure_of_event fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' h_omega_ge_half h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, product_multiplicativity_entropy_decomposition_determinant.prod_measure_of_pair_event μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => B (s * X x)),
      product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' h_omega_ge_half h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [product_multiplicativity_entropy_decomposition_determinant.prod_covariance_snd μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ

private lemma count_X_decay {ε θ : ℝ} (hD : shifted_density_bound ε θ) (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : sumset_balance_condition ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : tail_measure_sum μ₁ μ₂ X Y r ≤ θ) :
    conditional_expectation_def μ₁ (fun x => s * X x) lam (4 * R) ≤
      (conditional_expectation_def μ₁ (fun x => s * X x) lam R + conditional_expectation_def μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := product_independence_X ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := product_measure_tail_bound μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.finset_prod_x μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (product_multiplicativity_entropy_decomposition_determinant.prod_measure_is_probability μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [product_multiplicativity_entropy_decomposition_determinant.prod_mgf_fst μ₁ μ₂ h₂ (fun x => s * X x) lam,
    product_multiplicativity_entropy_decomposition_determinant.prod_mgf_fst μ₁ μ₂ h₂ (fun x => s * X x) lam,
    product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.measure_of_event (fun y => (R : ℤ) < s * Y y) ≤ μ₂.measure_of_event (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    measure_mono_entropy_measure_bound μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := product_multiplicativity_entropy_decomposition_determinant.probability_bound_by_mgf_quantity μ₂ h₂ (fun y => s * Y y) mu R
  linarith

private lemma count_Y_decay {ε θ : ℝ} (hD : shifted_density_bound ε θ) (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : sumset_balance_condition ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : tail_measure_sum μ₁ μ₂ X Y r ≤ θ) :
    conditional_expectation_def μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (conditional_expectation_def μ₂ (fun y => s * Y y) mu R + conditional_expectation_def μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := product_independence_Y ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := product_measure_tail_bound μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.finset_prod_x μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (product_multiplicativity_entropy_decomposition_determinant.prod_measure_is_probability μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [product_multiplicativity_entropy_decomposition_determinant.prod_mgf_snd μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    product_multiplicativity_entropy_decomposition_determinant.prod_mgf_snd μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.measure_of_event (fun x => (R : ℤ) < s * X x) ≤ μ₁.measure_of_event (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    measure_mono_entropy_measure_bound μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := product_multiplicativity_entropy_decomposition_determinant.probability_bound_by_mgf_quantity μ₁ h₁ (fun x => s * X x) lam R
  linarith

private lemma count_X_zero_bound {ε θ : ℝ} (morphism_evaluation_at_points : base_density_bound ε θ) (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : sumset_balance_condition ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : tail_measure_sum μ₁ μ₂ X Y 0 ≤ θ) :
    conditional_expectation_def μ₁ (fun x => s * X x) lam 0 ≤
      (conditional_expectation_def μ₁ (fun x => s * X x) lam 0 + conditional_expectation_def μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := product_independence_X ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := product_measure_tail_bound μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := morphism_evaluation_at_points (μ₁.finset_prod_x μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (product_multiplicativity_entropy_decomposition_determinant.prod_measure_is_probability μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [product_multiplicativity_entropy_decomposition_determinant.prod_mgf_fst μ₁ μ₂ h₂ (fun x => s * X x) lam,
    product_multiplicativity_entropy_decomposition_determinant.product_measure_fiber_measure μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.measure_of_event (fun y => 0 < s * Y y) ≤ μ₂.measure_of_event (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    measure_mono_entropy_measure_bound μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := product_multiplicativity_entropy_decomposition_determinant.probability_bound_by_mgf_quantity μ₂ h₂ (fun y => s * Y y) mu 0
  linarith

private lemma count_Y_zero_bound {ε θ : ℝ} (morphism_evaluation_at_points : base_density_bound ε θ) (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : sumset_balance_condition ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : tail_measure_sum μ₁ μ₂ X Y 0 ≤ θ) :
    conditional_expectation_def μ₂ (fun y => s * Y y) mu 0 ≤
      (conditional_expectation_def μ₂ (fun y => s * Y y) mu 0 + conditional_expectation_def μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := product_independence_Y ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := product_measure_tail_bound μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := morphism_evaluation_at_points (μ₁.finset_prod_x μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (product_multiplicativity_entropy_decomposition_determinant.prod_measure_is_probability μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [product_multiplicativity_entropy_decomposition_determinant.prod_mgf_snd μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    product_multiplicativity_entropy_decomposition_determinant.product_measure_first_projection μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.measure_of_event (fun x => 0 < s * X x) ≤ μ₁.measure_of_event (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    measure_mono_entropy_measure_bound μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := product_multiplicativity_entropy_decomposition_determinant.probability_bound_by_mgf_quantity μ₁ h₁ (fun x => s * X x) lam 0
  linarith

private lemma zero_count_implies_unit_measure (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : conditional_expectation_def μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : conditional_expectation_def μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.measure_of_event (fun ω => X ω = 0) = 1 := by
  apply measure_complement_nonpos_implies_one μ hμ
  have p₁ := product_multiplicativity_entropy_decomposition_determinant.probability_bound_by_mgf_quantity μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := product_multiplicativity_entropy_decomposition_determinant.probability_bound_by_mgf_quantity μ hμ (fun ω => -1 * X ω) lam 0
  have := measure_subadditive μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith

theorem product_measure_concentration_bound : entropy_axioms → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    sumset_balance_condition ε μ₁ μ₂ X lam Y mu W →
    (tail_measure_sum μ₁ μ₂ X Y 0 ≤ θ → (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → tail_measure_sum μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      conditional_entropy_sum μ₁ X lam (4 * R) + conditional_entropy_sum μ₂ Y mu (4 * R) ≤
        (conditional_entropy_sum μ₁ X lam R + conditional_entropy_sum μ₂ Y mu R) / 8 := by
  intro f_is_additive ε hε epsilon_minus_one_mem
  obtain ⟨θ₁, hθ₁, theta_shift_bound, hD⟩ := existence_theta_shifted f_is_additive ε hε epsilon_minus_one_mem
  obtain ⟨lattice_height_bound, hθ₀, -, morphism_evaluation_at_points⟩ := existence_theta_base f_is_additive ε hε epsilon_minus_one_mem
  refine ⟨min θ₁ lattice_height_bound, lt_min hθ₁ hθ₀, (min_le_left _ _).trans (by linarith), ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : tail_measure_sum μ₁ μ₂ X Y 0 ≤ lattice_height_bound := ht.trans (min_le_right _ _)
    have a₁ := count_X_zero_bound morphism_evaluation_at_points μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := count_X_zero_bound morphism_evaluation_at_points μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := count_Y_zero_bound morphism_evaluation_at_points μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := count_Y_zero_bound morphism_evaluation_at_points μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := conditional_expectation_nonneg μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := conditional_expectation_nonneg μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := conditional_expectation_nonneg μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := conditional_expectation_nonneg μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [product_multiplicativity_entropy_decomposition_determinant.prod_measure_of_pair_event μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      zero_count_implies_unit_measure μ₁ h₁ X lam (by linarith) (by linarith),
      zero_count_implies_unit_measure μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hθ : min θ₁ lattice_height_bound ≤ θ₁ := min_le_left _ _
    have ht' : tail_measure_sum μ₁ μ₂ X Y r ≤ θ₁ := ht.trans hθ
    have h_r_le_theta_r : (r : ℝ) ≤ θ₁ * R := hrR.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ₁ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right theta_shift_bound (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := count_X_decay hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR h_r_le_theta_r ht'
    have a₂ := count_X_decay hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR h_r_le_theta_r ht'
    have b₁ := count_Y_decay hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR h_r_le_theta_r ht'
    have b₂ := count_Y_decay hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR h_r_le_theta_r ht'
    have c₁ := conditional_expectation_nonneg μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := conditional_expectation_nonneg μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := conditional_expectation_nonneg μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := conditional_expectation_nonneg μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [symmetric_count_decomposition, symmetric_count_decomposition, symmetric_count_decomposition, symmetric_count_decomposition]
    linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.product_measure_concentration
