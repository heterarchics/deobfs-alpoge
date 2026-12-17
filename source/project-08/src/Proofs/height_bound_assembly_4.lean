module
public import Proofs.derivation_matrix_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

private lemma height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma natDegree_le_of_le {k : Type} [Field k] {P : k[X][X]} {g₁ g₂ : ℕ} (h : bounded_bivariate_polynomial P g₁)
    (hg : g₁ ≤ g₂) : bounded_bivariate_polynomial P g₂ :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private lemma condition_monotone_in_parameters {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g₁ g₂ : ℕ} {H : ℝ} (h : homogeneous_eval_membership_relation F t y g₁ H f) (hg : g₁ ≤ g₂) : homogeneous_eval_membership_relation F t y g₂ H f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h1, h2, h3⟩ := h
  exact ⟨A, B, hB, natDegree_le_of_le hA hg, h_l1_norm_height.trans hg, h1, h2, h3⟩

private lemma degree_bound_monotone_height_bound_system {k F L M : Type} [Field k] [Field F] [NumberField F] [Field L]
    [Algebra k L] [Fintype M] {D : M → Derivation k L L} {z : valuation_data_diophantine_approximation_framework_2 L F} {S : Finset L}
    {Ξ : M → Finset L} {E E' : ℝ}
    (h : choice_admissibility D z S Ξ E) (hE : E ≤ E') : choice_admissibility D z S Ξ E' :=
  fun a b ha hb hw => (h a b ha hb hw).trans hE

private lemma iterate_growth_inequalities {G : ℕ → ℕ} (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) (g n : ℕ) :
    G^[40] g ≤ G^[99] g ∧ 2 * G^[40] g ≤ G^[99] g ∧
      G^[40] (g + G^[40] g + n) + G^[40] g ≤ G^[99] (g + n) := by
  obtain ⟨-, -, -, hmono, h_growth_3, -⟩ := h_alg_indep_basis G hG
  have hsum : ∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b :=
    fun i b x y hx hy => (h_growth_3 i b x y hx hy).1
  refine ⟨hmono 40 99 g g (by norm_num) le_rfl, ?_, ?_⟩
  · calc 2 * G^[40] g = G^[40] g + G^[40] g := by ring
      _ ≤ G^[41] g := hsum 40 g _ _ le_rfl le_rfl
      _ ≤ G^[99] g := hmono 41 99 g g (by norm_num) le_rfl
  · have hb : g + n ≤ G^[40] (g + n) := hmono 0 40 (g + n) (g + n) (by norm_num) le_rfl
    have hgb : G^[40] g ≤ G^[40] (g + n) := hmono 40 40 g (g + n) le_rfl (by omega)
    have h1 : g + G^[40] g + n ≤ G^[41] (g + n) := by
      have : g + n + G^[40] g ≤ G^[41] (g + n) := hsum 40 (g + n) (g + n) (G^[40] g) hb hgb
      omega
    have h2 : G^[40] (g + G^[40] g + n) ≤ G^[81] (g + n) := by
      rw [show 81 = 40 + 41 from rfl, Function.iterate_add_apply]
      exact hmono 40 40 _ _ le_rfl h1
    have h3 : G^[40] g ≤ G^[81] (g + n) := hmono 40 81 g (g + n) (by norm_num) (by omega)
    exact (hsum 81 (g + n) _ _ h2 h3).trans (hmono 82 99 (g + n) (g + n) (by norm_num) le_rfl)

private lemma set_difference_encard_bound {α : Type} {T B : Set α} {a b c : ℕ} (hT : (a : ℕ∞) < T.encard)
    (hB : B.encard ≤ b) (h : c + b ≤ a) : (c : ℕ∞) < (T \ B).encard := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have : T.encard ≤ (a : ℕ∞) :=
    calc T.encard ≤ (T \ B).encard + B.encard := Set.encard_le_encard_sdiff_add_encard T B
      _ ≤ c + b := add_le_add hc hB
      _ = ((c + b : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ a := by exact_mod_cast h
  exact absurd hT (not_lt.mpr this)

private lemma log_height_sum_bound_heights_valuations_kahler_3 {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] [NumberField F]
    (c : ι → F) (p : κ → F) (a b : ℕ) (gp X e : ℝ) (hgp : 0 < gp) (hX : 0 ≤ X) (hab : 2 * a ≤ b)
    (hc : ∑ j, ht (c j) ≤ a * X) (hp : ∑ l, ht (p l) ≤ a * X) :
    ((1 / gp) * (∑ j, Height.logHeight₁ (c j) + ∑ l, Height.logHeight₁ (p l)) + e) / finrank ℚ F ≤
      b * X / gp + max 0 e := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have moller_character_formula : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have nonvanishing_log_representation : ∀ x : F, Height.logHeight₁ x = finrank ℚ F * ht x := by
    intro x
    unfold ht
    field_simp
  simp only [nonvanishing_log_representation, ← Finset.mul_sum]
  have key : ((1 / gp) * (finrank ℚ F * ∑ j, ht (c j) + finrank ℚ F * ∑ l, ht (p l)) + e) /
      finrank ℚ F = (∑ j, ht (c j) + ∑ l, ht (p l)) / gp + e / finrank ℚ F := by
    field_simp
  rw [key]
  have hsum : ∑ j, ht (c j) + ∑ l, ht (p l) ≤ b * X :=
    calc ∑ j, ht (c j) + ∑ l, ht (p l) ≤ (2 * a : ℕ) * X := by push_cast; linarith
      _ ≤ b * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hX
  refine add_le_add (div_le_div_of_nonneg_right hsum hgp.le) ?_
  rcases le_total 0 e with he | he
  · exact (div_le_self he hd).trans (le_max_right _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg he (by linarith)).trans (le_max_left _ _)

theorem final_assembly_instance : final_assembly_of_all_preliminary_results := by
  intro h_alg_indep_basis h_intro_var_32 h_param_9 h_ring_hypothesis h_intro_2 h_galois_action h_approximation h_idempotent h_intro_var_25 G G' h_inj_result hr_applied
  obtain ⟨hG, hGG'⟩ := h_inj_result
  have hBS := h_intro_2 h_approximation h_alg_indep_basis h_intro_var_25 h_ring_hypothesis G hG hr_applied
  have h_mem_3 := h_galois_action h_approximation h_alg_indep_basis G hG hr_applied
  have apply_result := h_param_9 h_intro_var_32
  intro N Q err h_witness_40 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T infimum_related_value h_diff_det_2 total_coeff_degree h_approx_bound_10 hq
    h_card_sum hΦ h𝒰 hS hg' hQ hT
  obtain ⟨Z, ν, _, _, _, ρ, c, co, 𝒲, B, hcard, hρ, hSc, h_bound_63, h_extra_bound_2, h_5, card_b_le_g, hB, h_aeval_eq_zero⟩ :=
    hBS F K P₀ t y D g H A M φ P q Φ 𝒰 S infimum_related_value h_diff_det_2 total_coeff_degree h_approx_bound_10 h_card_sum hΦ h𝒰 hS
  obtain ⟨h_bound_49, h2, h_factorization_8⟩ := iterate_growth_inequalities h_alg_indep_basis hG g (N g')
  have h_iterate_le_2 : G^[40] g ≤ g' := h_bound_49.trans ((hGG' g).trans hg')
  set T' : Set ((M ⊕ ν → F) × (M → M ⊕ ν → F)) := {option_elim_selector | ∃ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F),
    (∀ i, x i ∈ T ∧ x i ∉ B) ∧ derivation_valuation_ring P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧
      implicit_point_condition ρ c option_elim_selector.1 option_elim_selector.2 ∧ (∀ i, option_elim_selector.1 (.inl i) = valuation_apply_x (x i) t) ∧
      (∀ u ∈ 𝒰, option_elim_selector.1 (.inr (co u)) = z.val u ∧
        ∀ s, option_elim_selector.2 s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
      ∑ l, ht (option_elim_selector.1 l) ≤ G^[40] g * (1 + H + ∑ i, (ht (valuation_apply_x (x i) t) + ht (valuation_apply_x (x i) y)))}
  have homog_vanishing : hom_dense_approximation (N g') T' := by
    intro R r_nonneg h_sign_order_bounds
    have h_equivariant_perm : (G^[40] (g + G^[40] g + N g') : ℕ∞) < (T \ B).encard :=
      set_difference_encard_bound hT card_b_le_g (h_factorization_8.trans (hGG' _))
    obtain ⟨x, h_prod_ne_zero, infimum_value, hxR⟩ := h_mem_3 F K P₀ t y D (g + G^[40] g) (N g') H A M φ P Φ 𝒲 R (T \ B) infimum_related_value
      (natDegree_le_of_le total_coeff_degree (Nat.le_add_right _ _)) (by omega)
      (fun f => condition_monotone_in_parameters (hΦ f) (Nat.le_add_right _ _))
      (fun O hO => ⟨(hB O hO.2).1, (hB O hO.2).2.2.1⟩)
      (fun h hh => ⟨(h_5 h hh).1.trans (Nat.le_add_left _ _), (h_5 h hh).2⟩) r_nonneg h_sign_order_bounds h_equivariant_perm
    have hstab : ∀ j, ∀ f ∈ (Sum.elim q x j).1, D f ∈ (Sum.elim q x j).1 := by
      rintro (j | i) f hf
      · exact hq j f hf
      · exact (hB (x i) (h_prod_ne_zero i).2).2.2.2 f hf
    obtain ⟨z, hz⟩ := h_idempotent F K D (A ⊕ M) P (Sum.elim q x) hstab
    obtain ⟨h_eigen, p, v, hV, existence_special_eigenvector, h_eigenvector_prop, h_last_obtain_2⟩ := h_aeval_eq_zero x z (fun i => (h_prod_ne_zero i).2) hz infimum_value
    refine ⟨(p, v), ⟨x, z, fun i => ⟨(h_prod_ne_zero i).1, (h_prod_ne_zero i).2⟩, hz, h_eigen, hV, existence_special_eigenvector, h_eigenvector_prop, h_last_obtain_2⟩, ?_⟩
    have hpx : (p ∘ Sum.inl) = fun i => valuation_apply_x (x i) t := funext existence_special_eigenvector
    change MvPolynomial.eval (p ∘ Sum.inl) R ≠ 0
    rw [hpx]
    exact hxR
  obtain ⟨⟨p, v⟩, card_result, h_j_bound_2⟩ := h_witness_40 g' Z M ν ρ (hcard.trans h_iterate_le_2)
    (fun i => (h_intro_var_25 (Z ⊕ M ⊕ ν) Empty (G^[40] g) g' (ρ i) 0).1 h_iterate_le_2 (hρ i)) F hQ c T'
    (fun option_elim_selector h_selector_def => by obtain ⟨x, z, -, -, -, hV, -⟩ := h_selector_def; exact hV) homog_vanishing
  obtain ⟨x, z, hx_eq, hz, h_eigen, -, existence_special_eigenvector, h_eigenvector_prop, h_last_obtain_2⟩ := card_result
  refine ⟨x, z, fun i => ⟨(hx_eq i).1, (hB _ (hx_eq i).2).2.2.1, (hB _ (hx_eq i).2).2.2.2⟩, hz,
    fun u hu => (h_eigen u hu).2, ?_⟩
  intro Ξ hs_component h_stabilizer_3
  have hU : ∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
      ∀ s, (P.pd ∘ Sum.inr) s u ∈ z.A ∧ v s (.inr (co u)) = z.val ((P.pd ∘ Sum.inr) s u) :=
    fun u hu => ⟨(h_eigen u hu).1, hz.inv u (h_eigen u hu).1 (h_eigen u hu).2, (h_eigen u hu).2, (h_eigenvector_prop u hu).1,
      fun s => ⟨hz.upper_range_set_is_closed (.inr s) u (h_eigen u hu).1, (h_eigenvector_prop u hu).2 s⟩⟩
  have h_exists_bound : ∀ b ∈ S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩,
      z.val b ≠ 0 ∧ ∃ j, c j = z.val b := by
    intro b hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hb
    change z.val (algebraMap F P.L c₀) ≠ 0 ∧ ∃ j, c j = z.val (algebraMap F P.L c₀)
    rw [(hz.const c₀).2]
    exact ⟨(hS c₀ hc₀).1, hSc c₀ hc₀⟩
  have hH : 0 ≤ H :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _).trans h_approx_bound_10
  have hX : 0 ≤ ∑ i, (ht (valuation_apply_x (x i) t) + ht (valuation_apply_x (x i) y)) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (height_nonneg_height_reduction_main_theorem _) (height_nonneg_height_reduction_main_theorem _)
  refine degree_bound_monotone_height_bound_system
    (apply_result F F P.L Z M ν (P.pd ∘ Sum.inr) z 𝒰 co _ Ξ c p v _ hU h_exists_bound hs_component h_stabilizer_3 h_j_bound_2) ?_
  refine log_height_sum_bound_heights_valuations_kahler_3 c p (G^[40] g) (G' g) _ _ _ (by positivity) (by linarith) (h2.trans (hGG' g))
    (h_bound_63.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) h_last_obtain_2

end valuation_height_bounds_4.heights_valuations_kahler
