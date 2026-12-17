module
public import Proofs.valuation_heights_kahler

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField diophantine_approximation_height_bounds

namespace singleton_case_implication

theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

theorem poly_height_nonneg_iterate_growth_and_height_nonneg {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ max_coeff_nat_abs G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _

theorem coeff_height_le_poly_height_height_bounds_and_field_lifts {F : Type} [Field F] [NumberField F] (G : F[X][X]) {i j : ℕ}
    (hx : (G.coeff i).coeff j ≠ 0) : ht ((G.coeff i).coeff j) ≤ max_coeff_nat_abs G := by
  have hi : i ∈ G.support := mem_support_iff.2 fun h => hx (by rw [h, coeff_zero])
  have hj : j ∈ (G.coeff i).support := mem_support_iff.2 hx
  calc ht ((G.coeff i).coeff j) ≤ ∑ j ∈ (G.coeff i).support, ht ((G.coeff i).coeff j) :=
        Finset.single_le_sum (f := fun j => ht ((G.coeff i).coeff j)) (fun _ _ => height_nonneg_height_reduction_main_theorem _) hj
    _ ≤ max_coeff_nat_abs G := Finset.single_le_sum (f := fun i => ∑ j ∈ (G.coeff i).support, ht ((G.coeff i).coeff j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _) hi

theorem poly_height_invariant_under_isometry {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (hf : ∀ x, ht (f x) = ht x) (G : F₀[X][X]) : max_coeff_nat_abs (G.map (mapRingHom f)) = max_coeff_nat_abs G := by
  have hinj : Function.Injective (mapRingHom f) := Polynomial.map_injective f f.injective
  unfold max_coeff_nat_abs
  rw [support_map_of_injective G hinj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_map, coe_mapRingHom, support_map_of_injective _ f.injective]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_map, hf]

theorem map_iff_height_bounds_and_field_lifts {A B : Type} [Field A] [Field B] (f : A →+* B) (G : A[X][X]) (m : ℕ) :
    bounded_bivariate_polynomial (G.map (mapRingHom f)) m ↔ bounded_bivariate_polynomial G m := by
  have hinj : Function.Injective (mapRingHom f) := Polynomial.map_injective f f.injective
  unfold bounded_bivariate_polynomial
  rw [natDegree_map_eq_of_injective hinj]
  simp only [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective f.injective]

theorem eval_eval_mul_const {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : A[X][X]) (a b : A) :
    (G.map (mapRingHom f)).evalEval (f a) (f b) = f (G.evalEval a b) := by
  have h2 : (G.map (mapRingHom f)).eval (C (f b)) = mapRingHom f (G.eval (C b)) := by
    rw [eval_map, eval, hom_eval₂]
    simp
  rw [evalEval, h2, coe_mapRingHom, eval_map, eval₂_at_apply]

theorem intermediate_field_surj_onto {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) (G : F[X][X])
    (hG : ∀ i j, (G.coeff i).coeff j ∈ E) : ∃ G₁ : E[X][X], G₁.map (mapRingHom (algebraMap E F)) = G := by
  have hG' : G ∈ lifts (mapRingHom (algebraMap E F)) := by
    refine (lifts_iff_coeff_lifts G).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (f := algebraMap E F) _).1
      ((lifts_iff_coeff_lifts (G.coeff i)).2 fun j => ⟨⟨_, hG i j⟩, rfl⟩)
    exact ⟨q, hq⟩
  exact (mem_lifts G).1 hG'

theorem adjoin_coe_preimage_eq_top {F : Type} [Field F] [NumberField F] (S : Set F) :
    adjoin ℚ (((↑) : adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  rw [← lift_inj, lift_adjoin, lift_top, Set.image_preimage_eq_of_subset]
  intro x hx
  exact ⟨⟨x, subset_adjoin ℚ S hx⟩, rfl⟩

theorem minimal_height_poly_exists {n : ℕ → ℕ} (hM : existence_of_special_polynomials n) {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {g : ℕ} (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (hg : kaehler_differential_rank F K = g) (h2 : 2 ≤ g) :
    ∃ (G₀ : F[X][X]) (t y : K), entropy_axioms_full G₀ t y ∧ bounded_bivariate_polynomial G₀ (n g) ∧
      ∀ (G : F[X][X]) (t' y' : K), entropy_axioms_full G t' y' → bounded_bivariate_polynomial G (n g) → max_coeff_nat_abs G₀ ≤ max_coeff_nat_abs G + 1 := by
  set S : Set ℝ := {r | ∃ (G : F[X][X]) (t y : K), entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G (n g) ∧ max_coeff_nat_abs G = r}
  obtain ⟨G, t, y, measurable_g, h_log_height_bound_6⟩ := hM F K hK (by rw [hg]; exact h2)
  rw [hg] at h_log_height_bound_6
  have kernel_nonzero : S.Nonempty := ⟨_, G, t, y, measurable_g, h_log_height_bound_6, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨G, t, y, -, -, rfl⟩; exact poly_height_nonneg_iterate_growth_and_height_nonneg G⟩
  obtain ⟨_, ⟨G₀, t₀, y₀, hm, hd, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt kernel_nonzero (lt_add_one (sInf S))
  refine ⟨G₀, t₀, y₀, hm, hd, fun G t' y' hG not_eventually_zero => ?_⟩
  have := csInf_le hbdd ⟨G, t', y', hG, not_eventually_zero, rfl⟩
  linarith

theorem bound_sum_h_sigma {a η₁ η₂ α β₁ β₂ K₁ K₂ h σ X₁ X₂ : ℝ} (ha : 0 ≤ a) (hη₁ : 4 * η₁ * α = 1) (trans_derivation : 0 ≤ η₁)
    (hη₂ : (1 + a) * η₂ = η₁) (hX₁ : X₁ ≤ α * (1 + (h + σ)) + β₁) (hX₂ : X₂ ≤ α * (1 + (h + σ)) + β₂)
    (hh : h ≤ η₂ * X₂ + K₂) (hσ : σ ≤ a * h + η₁ * X₁ + K₁) :
    h + σ ≤ 1 + 2 * (η₁ * (β₁ + β₂) + (1 + a) * K₂ + K₁) := by
  have e1 : (1 + a) * h ≤ (1 + a) * (η₂ * X₂ + K₂) := mul_le_mul_of_nonneg_left hh (by linarith)
  have e2 : η₁ * X₁ ≤ η₁ * (α * (1 + (h + σ)) + β₁) := mul_le_mul_of_nonneg_left hX₁ trans_derivation
  have eval_rename_sum_inr_eq_aeval_map : η₁ * X₂ ≤ η₁ * (α * (1 + (h + σ)) + β₂) := mul_le_mul_of_nonneg_left hX₂ trans_derivation
  have bounded_rational_projection_from_linear_map : (1 + a) * (η₂ * X₂ + K₂) = η₁ * X₂ + (1 + a) * K₂ := by
    rw [mul_add, ← mul_assoc, hη₂]
  have bounded_height_and_index_main_implication : η₁ * (α * (1 + (h + σ)) + β₁) + η₁ * (α * (1 + (h + σ)) + β₂) =
      (1 + (h + σ)) / 2 + η₁ * (β₁ + β₂) := by
    linear_combination ((1 + (h + σ)) / 2) * hη₁
  linarith

theorem encard_union_le_sum {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

theorem finite_set_fst_image_encard_bound {F : Type} {sub_equiv_inductive : Set (F × F)} {B : ℕ}
    (h : ∀ P ⊆ sub_equiv_inductive, P.Finite → (Prod.fst '' P).encard ≤ B) : (Prod.fst '' sub_equiv_inductive).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (Prod.fst '' sub_equiv_inductive).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, h_analytic_at_2⟩ := Set.exists_subset_encard_eq hk
  have h_last_mul_zero : X.Finite := Set.finite_of_encard_eq_coe h_analytic_at_2
  obtain ⟨P, h_weighted_homog_sum, hPf, gauss_theta_witness⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, h_last_mul_zero, rfl⟩
  have := h P h_weighted_homog_sum hPf
  rw [← gauss_theta_witness, h_analytic_at_2] at this
  norm_cast at this
  omega

variable {n : ℕ → ℕ}

theorem uniform_bound_on_fst_image_with_height (hF : number_field_height_lemmas_height_bound_conjecture_chain_3) (hL : ∀ d, good_state_structure {d} fun C L => L + C)
    (hK : ∀ d, hom_monotonicity_composition n {d} fun C L => L + C) {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    ∃ B : ℕ, ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
      (S : Set F) (σ : ℝ) (Q : Set (F × F)), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → kaehler_differential_rank F K = g → entropy_axioms_full G₀ t y →
      bounded_bivariate_polynomial G₀ (n g) →
      (∀ (G : F[X][X]) (t' y' : K), entropy_axioms_full G t' y' → bounded_bivariate_polynomial G (n g) → max_coeff_nat_abs G₀ ≤ max_coeff_nat_abs G + 1) →
      finrank ℚ (adjoin ℚ S) = k → 0 ≤ σ → (∀ x ∈ S, ht x ≤ max_coeff_nat_abs G₀ + σ) →
      (∀ i j, (G₀.coeff i).coeff j ∈ adjoin ℚ S) →
      (∀ p ∈ Q, p.1 ∈ adjoin ℚ S ∧ p.2 ∈ adjoin ℚ S ∧ G₀.evalEval p.1 p.2 = 0 ∧ σ ≤ ht p.1 + ht p.2) →
      (Prod.fst '' Q).encard ≤ B := by
  obtain ⟨c, hc⟩ := hF.1 k
  obtain ⟨commute_p_n_p_l, C₁, hL'⟩ := hL k (n g)
  obtain ⟨C, hC⟩ := hL' k (Set.mem_singleton k)
  set a := |C₁|
  set c' := |c|
  set α := (a + 1) * (c' + 1)
  have ha : 0 ≤ a := abs_nonneg _
  have hc' : 0 ≤ c' := abs_nonneg _
  have hα : 0 < α := by positivity
  set η₁ : ℝ := 1 / (4 * α) with eta1_def
  have h_eta1_pos : 0 < η₁ := by positivity
  have hη₁ : 4 * η₁ * α = 1 := by
    rw [eta1_def]
    field_simp
  obtain ⟨var_index_type, N₁, hK₁⟩ := hK k g hg η₁ h_eta1_pos
  obtain ⟨hk1_witness, hC₁⟩ := hK₁ k (Set.mem_singleton k)
  set a' := |var_index_type|
  have ha' : 0 ≤ a' := abs_nonneg _
  set η₂ : ℝ := η₁ / (1 + a') with h_eta_def_2
  have h_eta_pos_3 : 0 < η₂ := by positivity
  have hη₂ : (1 + a') * η₂ = η₁ := by
    rw [h_eta_def_2]
    field_simp
  obtain ⟨_, N₂, hK₂⟩ := hK k g hg η₂ h_eta_pos_3
  obtain ⟨hk_result, hC₂⟩ := hK₂ k (Set.mem_singleton k)
  set noetherian_operators_existence := max N₁ N₂
  set M := 1 + 2 * (η₁ * ((a * |C| + |hk1_witness|) + (a * |C| + |hk_result|)) + (1 + a') * (|hk_result| + 1) + |hk1_witness|)
  set Λ := a * (1 + M + (c' * (1 + M) + |C|))
  obtain ⟨B, hB⟩ := hF.2.1 k Λ
  refine ⟨commute_p_n_p_l + (noetherian_operators_existence + B), fun F K _ _ _ _ G₀ t y S σ Q hKc d_k_le_g hm hd exists_orthogonal_nilpotent_element hS hσ h_nilpotent_data h_deg hQ => ?_⟩
  set E := adjoin ℚ S
  set f : E →+* F := algebraMap E F
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := intermediate_field_surj_onto E G₀ h_deg
  have infimum_related_value : entropy_axioms_full (G₁.map (mapRingHom f)) t y := by rw [hG₁]; exact hm
  have total_coeff_degree : bounded_bivariate_polynomial G₁ (n g) := (map_iff_height_bounds_and_field_lifts f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : max_coeff_nat_abs G₁ = max_coeff_nat_abs G₀ := by rw [← hG₁, poly_height_invariant_under_isometry f h3]
  set h := max_coeff_nat_abs G₀
  have h0 : 0 ≤ h := poly_height_nonneg_iterate_growth_and_height_nonneg G₀
  set L := Real.log |(discr E : ℝ)|
  have h_valuation_comap : L ≤ c * (1 + (h + σ)) :=
    hc E (((↑) : E → F) ⁻¹' S) (h + σ) hS.le (adjoin_coe_preimage_eq_top S) (by linarith)
      fun x hx => by rw [← h3 x]; exact h_nilpotent_data _ hx
  set Q₀ : Set (E × E) := {p | ((p.1 : F), (p.2 : F)) ∈ Q}
  have heval : ∀ p ∈ Q₀, G₁.evalEval p.1 p.2 = 0 := fun p hp =>
    (map_eq_zero_iff f f.injective).1 (by rw [← eval_eval_mul_const, hG₁]; exact (hQ _ hp).2.2.1)
  have h_alg_indep_ext : ∀ p ∈ Q₀, σ ≤ ht p.1 + ht p.2 := fun p hp => by
    rw [← h3, ← h3]; exact (hQ _ hp).2.2.2
  have h_transpose_mul_inv : Prod.fst '' Q ⊆ f '' (Prod.fst '' Q₀) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p.1, (hQ p hp).1⟩, ⟨(⟨p.1, (hQ p hp).1⟩, ⟨p.2, (hQ p hp).2.1⟩), hp, rfl⟩, rfl⟩
  have h_vanishing_graded := hC E F K G₁ t y hS hKc (by rw [d_k_le_g]; exact hg) infimum_related_value total_coeff_degree
  set Λ₀ := a * (1 + h + (c' * (1 + (h + σ)) + |C|))
  have hmax : ∀ C₀ : ℝ, max 0 (L + C₀) ≤ c' * (1 + (h + σ)) + |C₀| := fun C₀ => by
    have e1 : c * (1 + (h + σ)) ≤ c' * (1 + (h + σ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    have e2 : 0 ≤ c' * (1 + (h + σ)) := mul_nonneg hc' (by linarith)
    exact max_le (by linarith [abs_nonneg C₀]) (by linarith [le_abs_self C₀])
  have h_det_norm_lower_bound : C₁ * (1 + max_coeff_nat_abs G₁ + max 0 (L + C)) ≤ Λ₀ := by
    rw [hh₁]
    have h_log_height_nonneg_2 : 0 ≤ 1 + h + max 0 (L + C) := by linarith [le_max_left 0 (L + C)]
    exact mul_le_mul (le_abs_self C₁) (by linarith [hmax C]) h_log_height_nonneg_2 ha
  set Small := {p ∈ Q₀ | ht p.1 + ht p.2 ≤ Λ₀}
  have hsplit : Prod.fst '' Q₀ ⊆ Prod.fst '' {p : E × E | G₁.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + max_coeff_nat_abs G₁ + max 0 (L + C)) < ht p.1 + ht p.2} ∪ Prod.fst '' Small := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hs : ht p.1 + ht p.2 ≤ Λ₀
    · exact Or.inr ⟨p, ⟨hp, hs⟩, rfl⟩
    · exact Or.inl ⟨p, ⟨heval p hp, lt_of_le_of_lt h_det_norm_lower_bound (not_le.mp hs)⟩, rfl⟩
  have h_j_bound_2 : (Prod.fst '' Small).encard ≤ ((noetherian_operators_existence + B : ℕ) : ℕ∞) := by
    by_cases hN : (noetherian_operators_existence : ℕ∞) < (Prod.fst '' Small).encard
    · have h_norm_nonzero : 0 ≤ Λ₀ := mul_nonneg ha (by
        have := mul_nonneg hc' (by linarith : (0 : ℝ) ≤ 1 + (h + σ))
        linarith [abs_nonneg C])
      have hN₁ : (N₁ : ℕ∞) < (Prod.fst '' Small).encard :=
        lt_of_le_of_lt (by exact_mod_cast le_max_left N₁ N₂) hN
      have hN₂ : (N₂ : ℕ∞) < (Prod.fst '' Small).encard :=
        lt_of_le_of_lt (by exact_mod_cast le_max_right N₁ N₂) hN
      have hT : ∀ p ∈ Small, G₁.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ Λ₀ + h :=
        fun p hp => ⟨heval p hp.1, by linarith [hp.2]⟩
      obtain ⟨-, p, hpT, hp⟩ := hC₁ E F K G₁ t y Small (Λ₀ + h) hS hKc d_k_le_g infimum_related_value total_coeff_degree (by rw [hh₁]; linarith) hT hN₁
      obtain ⟨⟨G', t', y', hm', hd', hh'⟩, -⟩ := hC₂ E F K G₁ t y Small (Λ₀ + h) hS hKc d_k_le_g infimum_related_value total_coeff_degree
        (by rw [hh₁]; linarith) hT hN₂
      set X₁ := Λ₀ + h + max 0 (L + hk1_witness)
      set X₂ := Λ₀ + h + max 0 (L + hk_result)
      have h1 : h ≤ max_coeff_nat_abs G' + 1 := by
        have := exists_orthogonal_nilpotent_element (G'.map (mapRingHom f)) t' y' hm' ((map_iff_height_bounds_and_field_lifts f G' _).2 hd')
        rwa [poly_height_invariant_under_isometry f h3] at this
      have h_height_bound_23 : max_coeff_nat_abs G' ≤ η₂ * X₂ + hk_result := hh'
      have hp' : ht p.1 + ht p.2 ≤ var_index_type * max_coeff_nat_abs G₁ + η₁ * X₁ + hk1_witness := hp
      have hX : ∀ C₀ : ℝ, Λ₀ + h + max 0 (L + C₀) ≤ α * (1 + (h + σ)) + (a * |C| + |C₀|) := fun C₀ => by
        have e1 : a * (1 + h) ≤ a * (1 + (h + σ)) := mul_le_mul_of_nonneg_left (by linarith) ha
        have e2 := hmax C₀
        simp only [Λ₀, α]
        nlinarith
      have boolean_weight : var_index_type * h ≤ a' * h := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      have h_house_bound_3 : h + σ ≤ M := bound_sum_h_sigma ha' hη₁ h_eta1_pos.le hη₂ (hX hk1_witness) (hX hk_result)
        (by linarith [le_abs_self hk_result]) (by rw [hh₁] at hp'; linarith [h_alg_indep_ext p hpT.1, le_abs_self hk1_witness])
      have hΛ : Λ₀ ≤ Λ := by
        have e1 : c' * (1 + (h + σ)) ≤ c' * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc'
        exact mul_le_mul_of_nonneg_left (by linarith) ha
      have hsub : Prod.fst '' Small ⊆ {x : E | ht x ≤ Λ} := by
        rintro _ ⟨q, hq, rfl⟩
        show ht q.1 ≤ Λ
        linarith [hq.2, height_nonneg_height_reduction_main_theorem q.2]
      refine (Set.encard_le_encard hsub).trans ((hB E hS.le).trans ?_)
      exact_mod_cast Nat.le_add_left B noetherian_operators_existence
    · exact (not_lt.mp hN).trans (by exact_mod_cast Nat.le_add_right noetherian_operators_existence B)
  calc (Prod.fst '' Q).encard ≤ (f '' (Prod.fst '' Q₀)).encard := Set.encard_le_encard h_transpose_mul_inv
    _ ≤ (Prod.fst '' Q₀).encard := Set.encard_image_le _ _
    _ ≤ _ := (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((commute_p_n_p_l + (noetherian_operators_existence + B) : ℕ) : ℕ∞) := by
      push_cast
      exact add_le_add h_vanishing_graded (by exact_mod_cast h_j_bound_2)

theorem uniform_bound_on_finite_zero_set_fst_image (hF : number_field_height_lemmas_height_bound_conjecture_chain_3) (hL : ∀ d, good_state_structure {d} fun C L => L + C)
    (hK : ∀ d, hom_monotonicity_composition n {d} fun C L => L + C) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    ∃ B : ℕ, ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
      (P : Set (F × F)), finrank ℚ F = d → transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → kaehler_differential_rank F K = g → entropy_axioms_full G₀ t y → bounded_bivariate_polynomial G₀ (n g) →
      (∀ (G : F[X][X]) (t' y' : K), entropy_axioms_full G t' y' → bounded_bivariate_polynomial G (n g) → max_coeff_nat_abs G₀ ≤ max_coeff_nat_abs G + 1) →
      P.Finite → (∀ p ∈ P, G₀.evalEval p.1 p.2 = 0) → (Prod.fst '' P).encard ≤ B := by
  choose algebraic_dependence_decomposition hBf using uniform_bound_on_fst_image_with_height hF hL hK hg
  refine ⟨∑ k ∈ Finset.range (d + 1), algebraic_dependence_decomposition k,
    fun F K _ _ _ _ G₀ t y P h_exists_f hKc d_k_le_g hm hd exists_orthogonal_nilpotent_element hP h_solution_exists => ?_⟩
  set s : F × F → ℝ := fun p => ht p.1 + ht p.2
  have hs0 : ∀ p, 0 ≤ s p := fun p => add_nonneg (height_nonneg_height_reduction_main_theorem _) (height_nonneg_height_reduction_main_theorem _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : F × F → Set F := fun p => Z ∪ {x | ∃ q ∈ P, s q ≤ s p ∧ (x = q.1 ∨ x = q.2)}
  set Φ : F × F → IntermediateField ℚ F := fun p => adjoin ℚ (T p)
  have hmono : ∀ p q, s p ≤ s q → Φ p ≤ Φ q := fun p q hpq =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans hpq, hx⟩)
  have hle : ∀ p, finrank ℚ (Φ p) ≤ d := fun p =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans h_exists_f)
  have hcov : Prod.fst '' P ⊆ ⋃ k ∈ Finset.range (d + 1), Prod.fst '' {p ∈ P | finrank ℚ (Φ p) = k} := by
    rintro _ ⟨p, hp, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle p))) ⟨p, ⟨hp, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((encard_union_le_sum _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {p ∈ P | finrank ℚ (Φ p) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨p₀, hp₀, h_min_valuation⟩ := Set.exists_min_image R s (hP.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ q ∈ R, Φ q = Φ p₀ := fun q hq => by
    rcases le_total (s q) (s p₀) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hq.2.trans hp₀.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hp₀.2.trans hq.2.symm)).symm
  have hT : ∀ x ∈ T p₀, ht x ≤ max_coeff_nat_abs G₀ + s p₀ := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨q, hq, hqs, rfl | rfl⟩)
    · linarith [coeff_height_le_poly_height_height_bounds_and_field_lifts G₀ hx, hs0 p₀]
    · linarith [height_nonneg_height_reduction_main_theorem q.2, poly_height_nonneg_iterate_growth_and_height_nonneg G₀]
    · linarith [height_nonneg_height_reduction_main_theorem q.1, poly_height_nonneg_iterate_growth_and_height_nonneg G₀]
  have h_deg : ∀ i j, (G₀.coeff i).coeff j ∈ Φ p₀ := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]; exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ q ∈ R, q.1 ∈ Φ p₀ ∧ q.2 ∈ Φ p₀ := fun q hq => by
    rw [← hΦ q hq]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨q, hq.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨q, hq.1, le_rfl, Or.inr rfl⟩)⟩
  exact hBf k F K G₀ t y (T p₀) (s p₀) R hKc d_k_le_g hm hd exists_orthogonal_nilpotent_element hp₀.2 (hs0 p₀) hT h_deg
    fun q hq => ⟨(hmem q hq).1, (hmem q hq).2, h_solution_exists q hq.1, h_min_valuation q hq⟩

end singleton_case_implication

open singleton_case_implication in
theorem main_result_instance_heights_valuations_kahler_3 : singleton_case_implication := by
  intro hP hF n hM hL hK g hg d
  obtain ⟨B, hB⟩ := uniform_bound_on_finite_zero_set_fst_image hF hL hK hg d
  obtain ⟨c, hc⟩ := hP (n g)
  refine ⟨c * (B + 1), fun F _ _ h_exists_f K _ _ hKc d_k_le_g => ?_⟩
  obtain ⟨G₀, t, y, hm, hd, exists_orthogonal_nilpotent_element⟩ := minimal_height_poly_exists hM hKc d_k_le_g hg
  have h_solution_exists : (Prod.fst '' {p : F × F | G₀.evalEval p.1 p.2 = 0}).encard ≤ B :=
    finite_set_fst_image_encard_bound fun P h_weighted_homog_sum hPf => hB F K G₀ t y P h_exists_f hKc d_k_le_g hm hd exists_orthogonal_nilpotent_element hPf fun p hp => h_weighted_homog_sum hp
  calc (upper_range_set F K).encard ≤ c * ((Prod.fst '' {p : F × F | G₀.evalEval p.1 p.2 = 0}).encard + 1) :=
        (hc F K G₀ t y hKc hm hd).1
    _ ≤ c * ((B : ℕ∞) + 1) := by gcongr
    _ = ((c * (B + 1) : ℕ) : ℕ∞) := by push_cast; rfl

end valuation_height_bounds_4.heights_valuations_kahler
