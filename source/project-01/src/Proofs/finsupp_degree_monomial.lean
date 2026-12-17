import Mathlib
import Proofs.weighted_norm_convergence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B.finsupp_degree_monomial_lemmas

open scoped NNReal ENNReal

noncomputable section

def degree_2 {local_state_type : Type} [Fintype local_state_type] (f : local_state_type →₀ ℕ) : ℕ := ∑ j, f j

theorem total_degree_add {local_state_type : Type} [Fintype local_state_type] (f g : local_state_type →₀ ℕ) : degree_2 (f + g) = degree_2 f + degree_2 g := by
  simp [degree_2, Finset.sum_add_distrib]

def weighted_finsupp_sum_finsupp_degree_monomial_lemmas {local_state_type : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → local_state_type →₀ ℕ) : local_state_type →₀ ℕ := ∑ i, χ i • b i

theorem weighted_sum_zero_weights_finsupp_degree_monomial_lemmas {local_state_type : Type} {r : ℕ} (b : Fin r → local_state_type →₀ ℕ) : weighted_finsupp_sum_finsupp_degree_monomial_lemmas 0 b = 0 := by
  simp [weighted_finsupp_sum_finsupp_degree_monomial_lemmas]

theorem weighted_sum_single_increment {local_state_type : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → local_state_type →₀ ℕ) (i : Fin r) :
    weighted_finsupp_sum_finsupp_degree_monomial_lemmas (χ + Pi.single i 1) b = weighted_finsupp_sum_finsupp_degree_monomial_lemmas χ b + b i := by
  simp only [weighted_finsupp_sum_finsupp_degree_monomial_lemmas, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def monomial_product_finsupp_degree_monomial_lemmas {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem monomial_product_zero_exponents {r : ℕ} (lam : Fin r → ℂ) : monomial_product_finsupp_degree_monomial_lemmas lam 0 = 1 := by
  simp [monomial_product_finsupp_degree_monomial_lemmas]

theorem monomial_product_single_increment {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    monomial_product_finsupp_degree_monomial_lemmas lam (χ + Pi.single i 1) = monomial_product_finsupp_degree_monomial_lemmas lam χ * lam i := by
  simp only [monomial_product_finsupp_degree_monomial_lemmas, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem monomial_map_additive {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation x (a + b) = ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation x a * ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation x b := by
  simp [ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation, pow_add, Finset.prod_mul_distrib]

theorem rational_weight_additive {local_state_type : Type} {ℓ : ℕ} (κ : local_state_type → Fin ℓ → ℚ) (a b : local_state_type →₀ ℕ) :
    ideal_geometry_conjectures.F.sum_lo_sq_times κ (a + b) = ideal_geometry_conjectures.F.sum_lo_sq_times κ a + ideal_geometry_conjectures.F.sum_lo_sq_times κ b := by
  unfold ideal_geometry_conjectures.F.sum_lo_sq_times
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem finsupp_order_well_founded {local_state_type : Type} [Finite local_state_type] (lt : (local_state_type →₀ ℕ) → (local_state_type →₀ ℕ) → Prop)
    [IsStrictTotalOrder (local_state_type →₀ ℕ) lt] (height_sum_bound_root_of_unity_height : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := local_state_type →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases moller_character_formula : d = 0
  · rw [moller_character_formula, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := height_sum_bound_root_of_unity_height 0 d (f m) (h0 d moller_character_formula)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem exists_dual_optimal {local_state_type : Type} [Finite local_state_type] (E : Set (local_state_type →₀ ℕ)) :
    ∃ G : Finset (local_state_type →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem division_lemma_main {local_state_type : Type} [Fintype local_state_type] {r : ℕ} (lt : (local_state_type →₀ ℕ) → (local_state_type →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (height_sum_bound_root_of_unity_height : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (local_state_type →₀ ℕ)) (bs bs' : Fin r → local_state_type →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : local_state_type →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (index_three : local_state_type →₀ ℕ), index_three ∉ E ∧ b + weighted_finsupp_sum_finsupp_degree_monomial_lemmas χ bs' = index_three + weighted_finsupp_sum_finsupp_degree_monomial_lemmas χ bs ∧
      degree_2 b ≤ degree_2 index_three + (∑ i, degree_2 (bs i)) * ∑ i, χ i ∧
      ∀ (ν : local_state_type → ℂ) (lam : Fin r → ℂ), (∀ i, ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν (bs i) = lam i * ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν (bs' i)) →
        ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν b = monomial_product_finsupp_degree_monomial_lemmas lam χ * ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν index_three := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact height_sum_bound_root_of_unity_height _ _ δ (hlt i)
    obtain ⟨χ, index_three, corollary_Q, fiber_product_construction, total_coeff_degree, h_nat_degree_bound_3⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), index_three, corollary_Q, ?_, ?_, ?_⟩
    · rw [weighted_sum_single_increment, weighted_sum_single_increment, hδ]
      calc bs i + δ + (weighted_finsupp_sum_finsupp_degree_monomial_lemmas χ bs' + bs' i) = (bs' i + δ + weighted_finsupp_sum_finsupp_degree_monomial_lemmas χ bs') + bs i := by abel
        _ = (index_three + weighted_finsupp_sum_finsupp_degree_monomial_lemmas χ bs) + bs i := by rw [fiber_product_construction]
        _ = index_three + (weighted_finsupp_sum_finsupp_degree_monomial_lemmas χ bs + bs i) := by abel
    · have e1 : degree_2 b = degree_2 (bs i) + degree_2 δ := by rw [hδ]; exact total_degree_add _ _
      have e2 : degree_2 (bs' i + δ) = degree_2 (bs' i) + degree_2 δ := total_degree_add _ _
      have phi_preserves_sum_condition : degree_2 (bs i) ≤ ∑ k, degree_2 (bs k) :=
        Finset.single_le_sum (f := fun k => degree_2 (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have bounded_rational_projection_from_linear_map : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [bounded_rational_projection_from_linear_map, mul_add, mul_one]
      generalize (∑ k, degree_2 (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, degree_2 (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [monomial_product_single_increment, hδ, monomial_map_additive, hrel i, mul_assoc, ← monomial_map_additive, h_nat_degree_bound_3 ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [weighted_sum_zero_weights_finsupp_degree_monomial_lemmas], by simp, fun ν lam _ => by simp [monomial_product_zero_exponents]⟩

def finsupp_right_component {Y local_state_type : Type} [Finite local_state_type] (γ : Y ⊕ local_state_type →₀ ℕ) : local_state_type →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def finsupp_split_map {Y local_state_type : Type} [Finite Y] [Finite local_state_type] {r : ℕ} (chi_extended : (local_state_type →₀ ℕ) → Fin r → ℕ)
    (f_map : (local_state_type →₀ ℕ) → local_state_type →₀ ℕ) (γ : Y ⊕ local_state_type →₀ ℕ) : Y ⊕ (Fin r ⊕ local_state_type) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (chi_extended (finsupp_right_component γ)) (fun j => f_map (finsupp_right_component γ) j)))

def reindex_mv_power_series {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem reindex_coeff_at_image {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (reindex_mv_power_series e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem reindex_coeff_outside_range {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (reindex_mv_power_series e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold reindex_mv_power_series
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem decompose_sum_2 {Y local_state_type : Type} [Finite Y] [Finite local_state_type] {r : ℕ} (chi_extended : (local_state_type →₀ ℕ) → Fin r → ℕ)
    (f_map : (local_state_type →₀ ℕ) → local_state_type →₀ ℕ) (γ : Y ⊕ local_state_type →₀ ℕ) :
    ideal_geometry_conjectures.B.extract_third_component_finsupp (finsupp_split_map chi_extended f_map γ) = f_map (finsupp_right_component γ) := by
  ext j
  simp only [ideal_geometry_conjectures.B.extract_third_component_finsupp, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem injective_finsupp_degree_monomial_lemmas {Y local_state_type : Type} [Fintype Y] [Fintype local_state_type] {r : ℕ} (chi_extended : (local_state_type →₀ ℕ) → Fin r → ℕ)
    (f_map : (local_state_type →₀ ℕ) → local_state_type →₀ ℕ) (bs bs' : Fin r → local_state_type →₀ ℕ)
    (fiber_product_construction : ∀ b, b + weighted_finsupp_sum_finsupp_degree_monomial_lemmas (chi_extended b) bs' = f_map b + weighted_finsupp_sum_finsupp_degree_monomial_lemmas (chi_extended b) bs) :
    Function.Injective (finsupp_split_map (Y := Y) chi_extended f_map) := by
  intro h_gamma_lt h_intro_120 h
  have hY : ∀ y, h_gamma_lt (Sum.inl y) = h_intro_120 (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have h_eval_product : chi_extended (finsupp_right_component h_gamma_lt) = chi_extended (finsupp_right_component h_intro_120) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have corollary_Q : f_map (finsupp_right_component h_gamma_lt) = f_map (finsupp_right_component h_intro_120) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have norm_sq_eq_4 : finsupp_right_component h_gamma_lt = finsupp_right_component h_intro_120 := by
    have h1 := fiber_product_construction (finsupp_right_component h_gamma_lt)
    have h2 := fiber_product_construction (finsupp_right_component h_intro_120)
    rw [h_eval_product, corollary_Q, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun norm_sq_eq_4 j

theorem wt_eq_prod_pow {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    ideal_geometry_conjectures.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [ideal_geometry_conjectures.B.wt]

theorem wt_le_pow {Y local_state_type : Type} [Fintype Y] [Fintype local_state_type] {r : ℕ} (chi_extended : (local_state_type →₀ ℕ) → Fin r → ℕ)
    (f_map : (local_state_type →₀ ℕ) → local_state_type →₀ ℕ) (C : ℕ)
    (total_coeff_degree : ∀ b, degree_2 b ≤ degree_2 (f_map b) + C * ∑ i, chi_extended b i)
    (product_triple_homomorphism : Y ⊕ local_state_type → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ product_triple_homomorphism k) (γ : Y ⊕ local_state_type →₀ ℕ) :
    ideal_geometry_conjectures.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : local_state_type => s)))
      (finsupp_split_map chi_extended f_map γ) ≤ ideal_geometry_conjectures.B.wt product_triple_homomorphism γ := by
  rw [wt_eq_prod_pow, wt_eq_prod_pow, ENNReal.coe_le_coe]
  have hd := total_coeff_degree (finsupp_right_component γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : local_state_type => s)) k)
      ^ (finsupp_split_map chi_extended f_map γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, chi_extended (finsupp_right_component γ) i + degree_2 (f_map (finsupp_right_component γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + degree_2 (finsupp_right_component γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, chi_extended (finsupp_right_component γ) i + degree_2 (f_map (finsupp_right_component γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + degree_2 (finsupp_right_component γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, product_triple_homomorphism k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem eval_encoded_eq_eval_original {Y local_state_type : Type} [Fintype Y] [Fintype local_state_type] {r : ℕ} (chi_extended : (local_state_type →₀ ℕ) → Fin r → ℕ)
    (f_map : (local_state_type →₀ ℕ) → local_state_type →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : local_state_type → ℂ) (γ : Y ⊕ local_state_type →₀ ℕ)
    (hm : ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν (finsupp_right_component γ) = monomial_product_finsupp_degree_monomial_lemmas lam (chi_extended (finsupp_right_component γ)) * ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν (f_map (finsupp_right_component γ))) :
    ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation (Sum.elim y (Sum.elim lam ν)) (finsupp_split_map chi_extended f_map γ) = ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation (Sum.elim y ν) γ := by
  have h1 : ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν (finsupp_right_component γ) := by
    simp only [ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation (Sum.elim y (Sum.elim lam ν)) (finsupp_split_map chi_extended f_map γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (monomial_product_finsupp_degree_monomial_lemmas lam (chi_extended (finsupp_right_component γ)) * ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation ν (f_map (finsupp_right_component γ))) := by
    simp only [ideal_geometry_conjectures.B.monomial_product_monomial_span_quadratic_relation, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, monomial_product_finsupp_degree_monomial_lemmas]; rfl
  rw [h1, h2, hm]

theorem prod_min_one_le_rho {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end ideal_geometry_conjectures.B.finsupp_degree_monomial_lemmas

namespace ideal_geometry_conjectures.B

open scoped NNReal ENNReal

theorem opaque_theorem_power_series_weighted_norm_framework : ideal_geometry_conjectures.B.gl_valuation_lift := by
  intro Y local_state_type _ _ ℓ lt hlt height_sum_bound_root_of_unity_height h0 κ
  have := hlt
  classical
  have hwf := finsupp_degree_monomial_lemmas.finsupp_order_well_founded lt height_sum_bound_root_of_unity_height h0
  let E : Set (local_state_type →₀ ℕ) := {b | ∃ b', lt b' b ∧ ideal_geometry_conjectures.F.sum_lo_sq_times κ b' = ideal_geometry_conjectures.F.sum_lo_sq_times κ b}
  obtain ⟨G, hGE, hG⟩ := finsupp_degree_monomial_lemmas.exists_dual_optimal E
  let bs : Fin G.card → local_state_type →₀ ℕ := fun i => (G.equivFin.symm i : local_state_type →₀ ℕ)
  have h_entropy_bound_2 : ∀ i, ∃ b', lt b' (bs i) ∧ ideal_geometry_conjectures.F.sum_lo_sq_times κ b' = ideal_geometry_conjectures.F.sum_lo_sq_times κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' h_bs_prop using h_entropy_bound_2
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ box_power box_scalar_multiple, box_power ∉ E → box_scalar_multiple ∉ E → ideal_geometry_conjectures.F.sum_lo_sq_times κ box_power = ideal_geometry_conjectures.F.sum_lo_sq_times κ box_scalar_multiple → box_power = box_scalar_multiple := by
    intro box_power box_scalar_multiple h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) box_power box_scalar_multiple ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨box_power, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨box_scalar_multiple, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(h_bs_prop i).1, (h_bs_prop i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose chi_extended f_map h_fiber_bound fiber_product_construction total_coeff_degree h_nat_degree_bound_3 using
    finsupp_degree_monomial_lemmas.division_lemma_main lt hwf height_sum_bound_root_of_unity_height E bs bs' hgen (fun i => (h_bs_prop i).1)
  have he : Function.Injective (finsupp_degree_monomial_lemmas.finsupp_split_map (Y := Y) chi_extended f_map) := finsupp_degree_monomial_lemmas.injective_finsupp_degree_monomial_lemmas chi_extended f_map bs bs' fiber_product_construction
  have hr : ∀ h_bounded_meas, MvPowerSeries.coeff h_bounded_meas (finsupp_degree_monomial_lemmas.reindex_mv_power_series (finsupp_degree_monomial_lemmas.finsupp_split_map (Y := Y) chi_extended f_map) Φ) ≠ 0 →
      ∃ a, finsupp_degree_monomial_lemmas.finsupp_split_map (Y := Y) chi_extended f_map a = h_bounded_meas := by
    intro h_bounded_meas h
    by_contra hn
    exact h (finsupp_degree_monomial_lemmas.reindex_coeff_outside_range _ Φ h_bounded_meas hn)
  refine ⟨finsupp_degree_monomial_lemmas.reindex_mv_power_series (finsupp_degree_monomial_lemmas.finsupp_split_map (Y := Y) chi_extended f_map) Φ, ?_, ?_, ?_⟩
  · rw [ideal_geometry_conjectures.B.everywhere_convergent, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨product_triple_homomorphism, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ product_triple_homomorphism k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        finsupp_degree_monomial_lemmas.prod_min_one_le_rho product_triple_homomorphism⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, finsupp_degree_monomial_lemmas.degree_2 (bs i)))
      (fun _ : local_state_type => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold ideal_geometry_conjectures.B.weighted_norm_sum
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [finsupp_degree_monomial_lemmas.reindex_coeff_at_image he]
        have hw := finsupp_degree_monomial_lemmas.wt_le_pow chi_extended f_map _ total_coeff_degree product_triple_homomorphism s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [finsupp_degree_monomial_lemmas.reindex_coeff_outside_range _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [finsupp_degree_monomial_lemmas.decompose_sum_2, finsupp_degree_monomial_lemmas.decompose_sum_2] at hk ⊢
    exact hdist _ _ (h_fiber_bound _) (h_fiber_bound _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold ideal_geometry_conjectures.B.ev ideal_geometry_conjectures.B.eval_general
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [finsupp_degree_monomial_lemmas.reindex_coeff_at_image he, finsupp_degree_monomial_lemmas.eval_encoded_eq_eval_original chi_extended f_map y lam ν γ (h_nat_degree_bound_3 _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [finsupp_degree_monomial_lemmas.reindex_coeff_outside_range _ Φ γ' hn]

end ideal_geometry_conjectures.B
