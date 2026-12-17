module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal

namespace valuation_pullback_relations

def valuation_difference_subring {A Ψ : Type} [CommRing A] [Field Ψ] (W : Valuation Ψ ℝ≥0) (σ τ : A →+* Ψ) (I : Set ℝ≥0)
    (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I) : Subring A where
  carrier := {a | W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I}
  mul_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul]; exact mul_le_one' ha hb
    · rw [map_mul, map_mul]; exact mul_le_one' ha' hb'
    · refine hI ?_ (hmax _ he _ hd)
      rw [map_mul, map_mul, show σ a * σ b - τ a * τ b = σ a * (σ b - τ b) + (σ a - τ a) * τ b by ring]
      refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_left zero_le ha
      · rw [map_mul]; exact mul_le_of_le_one_right zero_le hb'
  one_mem' := ⟨by simp, by simp, by simpa using h0⟩
  add_mem' := by
    intro a b ⟨ha, ha', hd⟩ ⟨hb, hb', he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add]; exact Valuation.map_add_le _ ha hb
    · rw [map_add]; exact Valuation.map_add_le _ ha' hb'
    · refine hI ?_ (hmax _ hd _ he)
      rw [map_add, map_add, show σ a + σ b - (τ a + τ b) = (σ a - τ a) + (σ b - τ b) by ring]
      exact Valuation.map_add _ _ _
  zero_mem' := ⟨by simp, by simp, by simpa using h0⟩
  neg_mem' := by
    intro a ⟨ha, ha', hd⟩
    refine ⟨by rwa [map_neg, Valuation.map_neg], by rwa [map_neg, Valuation.map_neg], ?_⟩
    rwa [map_neg, map_neg, show -σ a - -τ a = -(σ a - τ a) by ring, Valuation.map_neg]

theorem valuation_subring_membership_valuation_pullback_relations {A Ψ : Type} [Field A] [Algebra dual_algebraic_closure_Q A] [Field Ψ] {W : Valuation Ψ ℝ≥0}
    {σ τ : A →+* Ψ} {I : Set ℝ≥0} (hI : IsLowerSet I) (h0 : 0 ∈ I) (hmax : ∀ r ∈ I, ∀ r' ∈ I, max r r' ∈ I)
    (h1 : ∀ r ∈ I, r < 1) {S : Set A} (hF : integral_closure_condition_valuation_independence_main_theorems (W.comap τ) Set.univ S)
    (hS : ∀ a ∈ S, W (σ a) ≤ 1 ∧ W (τ a) ≤ 1 ∧ W (σ a - τ a) ∈ I) {x : A} (hx : W (τ x) ≤ 1) :
    W (σ x) ≤ 1 ∧ W (τ x) ≤ 1 ∧ W (σ x - τ x) ∈ I := by
  have mem : ∀ y ∈ Subring.closure S, W (σ y) ≤ 1 ∧ W (τ y) ≤ 1 ∧ W (σ y - τ y) ∈ I := fun y hy =>
    (Subring.closure_le (t := valuation_difference_subring W σ τ I hI h0 hmax)).2 hS hy
  obtain ⟨a, ha, b, hb, hb1, hab⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  obtain ⟨h_mem_a, -, matrix_det_norm_lower_bound⟩ := mem a ha
  obtain ⟨-, -, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := mem b hb
  have decomp_partition : W (σ b) = 1 := by
    rw [show σ b = (σ b - τ b) + τ b by ring, Valuation.map_add_eq_of_lt_right, hb1]
    rw [hb1]; exact h1 _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hσ : σ x * σ b = σ a := by rw [← map_mul, hab]
  have hτ : τ x * τ b = τ a := by rw [← map_mul, hab]
  refine ⟨?_, hx, hI ?_ (hmax _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ matrix_det_norm_lower_bound)⟩
  · have := congrArg W hσ
    rw [map_mul, decomp_partition, mul_one] at this
    exact this ▸ h_mem_a
  · have e : (σ x - τ x) * (σ b * τ b) = σ a * (τ b - σ b) + (σ a - τ a) * σ b := by
      rw [← hσ, ← hτ]; ring
    have := congrArg W e
    rw [map_mul, map_mul, decomp_partition, hb1, mul_one, mul_one] at this
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, Valuation.map_sub_swap]; exact mul_le_of_le_one_left zero_le h_mem_a
    · rw [map_mul, decomp_partition, mul_one]

theorem derivation_family_reindex {F E Ω Ψ : Type} [Field F] [Field E] [Field Ω] [Field Ψ] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E]
    [Algebra dual_algebraic_closure_Q Ω] [Algebra dual_algebraic_closure_Q Ψ] {s : ultrametric_data} {W : Valuation Ψ ℝ≥0} {e : Ω →ₐ[dual_algebraic_closure_Q] Ψ} {b : E →ₐ[dual_algebraic_closure_Q] Ψ}
    (h : independent_pair_structure s W e b) (k : F →ₐ[dual_algebraic_closure_Q] Ω) : independent_pair_structure s W (e.comp k) b := by
  intro n x hx y
  exact h n (k ∘ x) (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem valuation_relation_comap {F E Φ Ψ : Type} [Field F] [Field E] [Field Φ] [Field Ψ] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E]
    [Algebra dual_algebraic_closure_Q Φ] [Algebra dual_algebraic_closure_Q Ψ] {s : ultrametric_data} {W : Valuation Ψ ℝ≥0} (l : Φ →ₐ[dual_algebraic_closure_Q] Ψ) {a : F →ₐ[dual_algebraic_closure_Q] Φ}
    {b : E →ₐ[dual_algebraic_closure_Q] Φ} (h : independent_pair_structure s W (l.comp a) (l.comp b)) : independent_pair_structure s (edge_point W l) a b := by
  intro n x hx y
  simpa [map_sum, map_mul] using h n x (fun c => by simpa [map_sum, map_smul] using hx c) y

theorem valuation_relation_preserved_under_map {Φ Ψ : Type} [Field Φ] [Field Ψ] [Algebra dual_algebraic_closure_Q Φ] [Algebra dual_algebraic_closure_Q Ψ] {s : ultrametric_data}
    {W : Valuation Ψ ℝ≥0} (hW : valuation_extends_value_group s W) (l : Φ →ₐ[dual_algebraic_closure_Q] Ψ) : valuation_extends_value_group s (edge_point W l) :=
  ⟨fun c => by simpa using hW.1 c, fun x => by simpa using hW.2 (l x)⟩

theorem valuation_pullback_composition {F Φ Ψ : Type} [Field F] [Field Φ] [Field Ψ] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Φ] [Algebra dual_algebraic_closure_Q Ψ]
    (W : Valuation Ψ ℝ≥0) (l : Φ →ₐ[dual_algebraic_closure_Q] Ψ) (a : F →ₐ[dual_algebraic_closure_Q] Φ) : edge_point (edge_point W l) a = edge_point W (l.comp a) :=
  Valuation.ext fun _ => rfl

end valuation_pullback_relations

open valuation_pullback_relations in
public theorem main_valuation_theorem_valuation_independence_main_theorems : elementary_row_addition := by
  intro _ hP hC hL hR _ hE h_support_finite_4 h_symplectic_invariance F _ _ G s g Ω _ _ w₀ u u' x hw₀ hu' hcu hcx hcong H
  obtain ⟨T, hT⟩ := id hcx
  obtain ⟨Ψ, _, _, b', e, hbe⟩ := (hP F Ω).1 g T hT.frame.basis
  obtain ⟨W, hW, h_bound_108, term_wsdrgv, h_generic⟩ := hE F Ω Ψ b' e s g x w₀ hbe hcx hw₀
  have w_eq_w0 : ∀ y, W (e y) = w₀ y := fun y => by rw [← term_wsdrgv]; rfl
  have hu'' : ∀ f, w₀ (u' f) = w₀ (u f) := fun f => DFunLike.congr_fun hu' f
  have h_indep_pair_10 : independent_pair_structure s W e b' := (hL F Ω Ψ b' e s W hW h_generic).1
  have h_edge_point : ∀ k : F →ₐ[dual_algebraic_closure_Q] Ω, edge_point W (e.comp k) = edge_point w₀ k := fun k =>
    Valuation.ext fun f => w_eq_w0 (k f)
  obtain ⟨τ₁, spec_map_compat, h_inner_add_le, pt₁⟩ := h_symplectic_invariance F G s g T Ω Ψ b' e u hT.frame.basis hbe
  obtain ⟨τ₂, h_spec_map_comp, -, pt₂⟩ := h_symplectic_invariance F G s g T Ω Ψ b' e u' hT.frame.basis hbe
  obtain ⟨c, hc⟩ : ∃ c, c = (τ₁ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp b' := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ, τ = τ₁.symm.trans τ₂ := ⟨_, rfl⟩
  rw [← hc] at h_inner_add_le pt₁
  have h_scaling_factor : (τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c = (τ₂ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp b' := by
    ext f; subst hτ hc; simp
  have fix : ∀ y, τ (e y) = e y := fun y => by
    have h : τ₁.symm (e y) = e y := τ₁.symm_apply_eq.2 (spec_map_compat y).symm
    rw [hτ, AlgEquiv.trans_apply, h, h_spec_map_comp]
  obtain ⟨Φ, _, _, i₁, i₂, h12⟩ := (hP F F).1 g T hT.frame.basis
  have lift : ∀ k : F →ₐ[dual_algebraic_closure_Q] Ω, edge_point w₀ k = edge_point w₀ u →
      ∃ l : Φ →ₐ[dual_algebraic_closure_Q] Ψ, l.comp i₁ = e.comp k ∧ l.comp i₂ = b' := by
    intro k hk
    have hd := (hL F F Ψ (e.comp k) b' s W hW (derivation_family_reindex h_indep_pair_10 k)).2.2 g (by rw [h_edge_point, hk]; exact hcu)
    exact ((hP F F).2 Ψ (e.comp k) b').2.2 Φ i₁ i₂ h12 hd
  obtain ⟨l, hl₁, hl₂⟩ := lift u rfl
  obtain ⟨l', hl'₁, hl'₂⟩ := lift u' hu'
  obtain ⟨μ, hμ, -⟩ := G.add i₁ i₂ (((hP F F).2 Φ i₁ i₂).2.1.1 h12).1
  have twelve_sum_le_mu : l.comp μ = c := G.injective _ _ (by
    rw [← G.map_pt l μ, hμ, map_add, G.map_pt l i₁, G.map_pt l i₂, hl₁, hl₂, pt₁, add_comm])
  have h_comp_eq_6 : l'.comp μ = (τ₂ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp b' := G.injective _ _ (by
    rw [← G.map_pt l' μ, hμ, map_add, G.map_pt l' i₁, G.map_pt l' i₂, hl'₁, hl'₂, pt₂, add_comm])
  have h_indep_pair_5 : independent_pair_structure s (edge_point W l) i₁ i₂ := valuation_relation_comap l (by rw [hl₁, hl₂]; exact derivation_family_reindex h_indep_pair_10 u)
  have h₁ : edge_point (edge_point W l) i₁ = edge_point w₀ u := by rw [valuation_pullback_composition, hl₁, h_edge_point]
  have h₂ : edge_point (edge_point W l) i₂ = x := by rw [valuation_pullback_composition, hl₂, h_bound_108]
  obtain ⟨hr_result, pos_log_bound⟩ := hR F F Φ i₁ i₂ s (edge_point W l) (valuation_relation_preserved_under_map hW l) g h12 (h₁ ▸ hcu) h_indep_pair_5
  obtain ⟨h_edge_result, h_result_18⟩ := H Φ i₁ i₂ μ h12 hμ (edge_point W l) (pos_log_bound (by rw [h₂]; exact hT.place)) h_indep_pair_5 h₁ h₂
  rw [valuation_pullback_composition, twelve_sum_le_mu] at h_result_18
  have h_independent_2 : independent_pair_structure s W c e := by
    have := h_support_finite_4 F Ω Ψ b' e s W hW g Φ i₁ i₂ μ l u h12 hl₁ hl₂ (by rw [h_bound_108]; exact hcx)
      (by rw [twelve_sum_le_mu]; exact h_result_18) h_generic h_edge_result
    rwa [twelve_sum_le_mu] at this
  have hΦ : ∀ z, W (l z) ≤ 1 → W (l' z) ≤ 1 ∧ W (l' z - l z) < 1 := by
    intro z hz
    have := valuation_subring_membership_valuation_pullback_relations (σ := (l' : Φ →+* Ψ)) (τ := (l : Φ →+* Ψ)) (isLowerSet_Iio 1)
      (show (0 : ℝ≥0) < 1 from zero_lt_one) (fun r hr r' hr' => max_lt hr hr') (fun r hr => hr) hr_result ?_ hz
    · exact ⟨this.1, this.2.2⟩
    rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have e₁ : l (i₁ f) = e (u f) := DFunLike.congr_fun hl₁ f
      have e₂ : l' (i₁ f) = e (u' f) := DFunLike.congr_fun hl'₁ f
      have hf' : w₀ (u f) ≤ 1 := by rw [← w_eq_w0, ← e₁]; exact hf
      show W (l' (i₁ f)) ≤ 1 ∧ W (l (i₁ f)) ≤ 1 ∧ W (l' (i₁ f) - l (i₁ f)) < 1
      rw [e₁, e₂, ← map_sub]
      simp only [w_eq_w0, hu'']
      exact ⟨hf', hf', hcong f hf'⟩
    · have e₁ : l (i₂ f) = b' f := DFunLike.congr_fun hl₂ f
      have e₂ : l' (i₂ f) = b' f := DFunLike.congr_fun hl'₂ f
      have hf' : W (b' f) ≤ 1 := by rw [← e₁]; exact hf
      show W (l' (i₂ f)) ≤ 1 ∧ W (l (i₂ f)) ≤ 1 ∧ W (l' (i₂ f) - l (i₂ f)) < 1
      rw [e₁, e₂, sub_self, map_zero]
      exact ⟨hf', hf', zero_lt_one⟩
  obtain ⟨S, hS1, h_s_exists⟩ := (hC F s (edge_point W c)).2 g h_result_18
  have gen : ∀ f ∈ S, W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) < 1 := by
    intro f hf
    have h1 : τ (c f) = l' (μ f) := (DFunLike.congr_fun h_scaling_factor f).trans (DFunLike.congr_fun h_comp_eq_6 f).symm
    have h2 : c f = l (μ f) := (DFunLike.congr_fun twelve_sum_le_mu f).symm
    rw [h1, h2]
    exact hΦ (μ f) (by rw [← h2]; exact hS1 f hf)
  obtain ⟨ρ, h_rho_def_2⟩ : ∃ ρ, ρ = S.sup fun f => W (τ (c f) - c f) := ⟨_, rfl⟩
  have hρ : ρ < 1 := by rw [h_rho_def_2]; exact (Finset.sup_lt_iff (by simp)).2 fun f hf => (gen f hf).2
  have hFs : ∀ f, W (c f) ≤ 1 → W (τ (c f)) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ := by
    intro f hf
    have := valuation_subring_membership_valuation_pullback_relations (σ := (τ : Ψ →+* Ψ).comp (c : F →+* Ψ)) (τ := (c : F →+* Ψ))
      (I := Set.Iic ρ) (isLowerSet_Iic ρ) (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr')
      (fun r hr => lt_of_le_of_lt hr hρ) h_s_exists ?_ hf
    · exact ⟨this.1, this.2.2⟩
    rintro y (hy | ⟨q, hq, rfl⟩)
    · have hy' : y ∈ S := Finset.mem_coe.1 hy
      show W (τ (c y)) ≤ 1 ∧ W (c y) ≤ 1 ∧ W (τ (c y) - c y) ≤ ρ
      exact ⟨(gen y hy').1, hS1 y hy', by rw [h_rho_def_2]; exact Finset.le_sup (f := fun f => W (τ (c f) - c f)) hy'⟩
    · show W (τ (c (algebraMap dual_algebraic_closure_Q F q))) ≤ 1 ∧ W (c (algebraMap dual_algebraic_closure_Q F q)) ≤ 1 ∧
        W (τ (c (algebraMap dual_algebraic_closure_Q F q)) - c (algebraMap dual_algebraic_closure_Q F q)) ≤ ρ
      rw [c.commutes, τ.commutes, sub_self, map_zero, hW.1 q]
      exact ⟨hq, hq, zero_le⟩
  obtain ⟨existence_witness, -⟩ := hR F Ω Ψ c e s W hW g h_inner_add_le h_result_18 h_independent_2
  have hΨ : ∀ y, W y ≤ 1 → W (τ y - y) ≤ ρ := by
    intro y hy
    have := valuation_subring_membership_valuation_pullback_relations (σ := (τ : Ψ →+* Ψ)) (τ := RingHom.id Ψ) (I := Set.Iic ρ) (isLowerSet_Iic ρ)
      (zero_le : (0 : ℝ≥0) ≤ ρ) (fun r hr r' hr' => max_le hr hr') (fun r hr => lt_of_le_of_lt hr hρ)
      (S := c '' {f | W (c f) ≤ 1} ∪ e '' {y | W (e y) ≤ 1}) (by rw [Valuation.comap_id]; exact existence_witness) ?_ hy
    · exact this.2.2
    rintro _ (⟨f, hf, rfl⟩ | ⟨z, hz, rfl⟩)
    · show W (τ (c f)) ≤ 1 ∧ W (c f) ≤ 1 ∧ W (τ (c f) - c f) ≤ ρ
      exact ⟨(hFs f hf).1, hf, (hFs f hf).2⟩
    · show W (τ (e z)) ≤ 1 ∧ W (e z) ≤ 1 ∧ W (τ (e z) - e z) ≤ ρ
      rw [fix, sub_self, map_zero]
      exact ⟨hz, hz, zero_le⟩
  refine ⟨Ψ, inferInstance, inferInstance, W, c, e, τ, ρ, hW, term_wsdrgv, h_independent_2, h_result_18, fix, ?_, hρ, ?_⟩
  · rw [h_scaling_factor, pt₂, pt₁, map_sub, G.map_pt, G.map_pt]; abel
  · intro f
    by_cases hf : f = 0
    · simp [hf]
    obtain ⟨q, hq⟩ := hW.2 f
    have zero_character_bounded_denominator : s.v q ≠ 0 := by rw [← hq]; exact (Valuation.ne_zero_iff W).2 hf
    have ha0 : algebraMap dual_algebraic_closure_Q Ψ q ≠ 0 := fun h0 => zero_character_bounded_denominator (by rw [← hW.1 q, h0, map_zero])
    obtain ⟨y, hy⟩ : ∃ y, y = f * (algebraMap dual_algebraic_closure_Q Ψ q)⁻¹ := ⟨_, rfl⟩
    have hfy : f = y * algebraMap dual_algebraic_closure_Q Ψ q := by rw [hy, inv_mul_cancel_right₀ ha0]
    have hy1 : W y ≤ 1 := le_of_eq (by rw [hy, map_mul, map_inv₀, hq, hW.1 q, mul_inv_cancel₀ zero_character_bounded_denominator])
    calc W (τ f - f) = W (τ y - y) * s.v q := by
          rw [hfy, map_mul, τ.commutes, ← sub_mul, map_mul, hW.1 q]
      _ ≤ ρ * W f := by rw [hq]; exact mul_le_mul_of_nonneg_right (hΨ y hy1) zero_le

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
