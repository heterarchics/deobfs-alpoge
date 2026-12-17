module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual

namespace quotient_map_properties

variable {F Φ Ω : Type} [Field F] [Algebra dual_algebraic_closure_Q F] [Field Φ] [Algebra dual_algebraic_closure_Q Φ] [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {g : ℕ}

theorem dual_map_scalar_mul {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} (u ψ : K) (y : Fin n → K) :
    eval_2 dual_algebraic_closure_Q (u * ψ) y = u • eval_2 dual_algebraic_closure_Q ψ y :=
  mul_smul _ _ _

theorem witness_nonzero (hB : dual_kaehler_jacobian_transcendence) {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} {ψ : K} {y : Fin n → K}
    (hy : AlgebraicIndependent dual_algebraic_closure_Q y) (hψ : ψ ≠ 0) : eval_2 dual_algebraic_closure_Q ψ y ≠ 0 := by
  rw [← mul_one ψ, dual_map_scalar_mul]
  exact smul_ne_zero hψ ((hB dual_algebraic_closure_Q K n y).2.1.1 hy)

theorem alg_hom_congruence (hM : dual_wronskian_transfer_dual_space_heights_3) (l : Φ →ₐ[dual_algebraic_closure_Q] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ}
    (h : eval_2 dual_algebraic_closure_Q ψ₁ y₁ = eval_2 dual_algebraic_closure_Q ψ₂ y₂) : eval_2 dual_algebraic_closure_Q (l ψ₁) (l ∘ y₁) = eval_2 dual_algebraic_closure_Q (l ψ₂) (l ∘ y₂) := by
  have h0 : ∑ j, eval_2 dual_algebraic_closure_Q ((![ψ₁, -ψ₂] : Fin 2 → Φ) j) ((![y₁, y₂] : Fin 2 → Fin n → Φ) j) = 0 := by
    rw [Fin.sum_univ_two]
    change eval_2 dual_algebraic_closure_Q ψ₁ y₁ + eval_2 dual_algebraic_closure_Q (-ψ₂) y₂ = 0
    rw [h]
    unfold eval_2
    rw [neg_smul, add_neg_cancel]
  have := (hM dual_algebraic_closure_Q Φ dual_algebraic_closure_Q Ω (RingHom.id dual_algebraic_closure_Q) (l : Φ →+* Ω) n 2 ![ψ₁, -ψ₂] ![y₁, y₂]
    (RingHom.ext fun c => by simp)).1 h0
  rw [Fin.sum_univ_two] at this
  change eval_2 dual_algebraic_closure_Q (l ψ₁) (l ∘ y₁) + eval_2 dual_algebraic_closure_Q (l (-ψ₂)) (l ∘ y₂) = 0 at this
  unfold eval_2 at this ⊢
  rwa [map_neg, neg_smul, add_neg_eq_zero] at this

theorem alg_hom_scalar_congruence (hM : dual_wronskian_transfer_dual_space_heights_3) (l : Φ →ₐ[dual_algebraic_closure_Q] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ} (c : dual_algebraic_closure_Q)
    (h : eval_2 dual_algebraic_closure_Q ψ₁ y₁ = eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q Φ c * ψ₂) y₂) :
    eval_2 dual_algebraic_closure_Q (l ψ₁) (l ∘ y₁) = algebraMap dual_algebraic_closure_Q Ω c • eval_2 dual_algebraic_closure_Q (l ψ₂) (l ∘ y₂) := by
  rw [alg_hom_congruence hM l h, map_mul, AlgHom.commutes, dual_map_scalar_mul]

theorem as_weighted_sum_eval_conjugate_independence (l : Φ →ₐ[dual_algebraic_closure_Q] Ω) (a b : F →ₐ[dual_algebraic_closure_Q] Φ) (φ : F) (x : Fin g → F) :
    wedge_product_def (l.comp a) (l.comp b) φ x = eval_2 dual_algebraic_closure_Q (l (a φ * b φ)) (l ∘ Fin.append (a ∘ x) (b ∘ x)) := by
  have e : l ∘ Fin.append (a ∘ x) (b ∘ x) = Fin.append ((l.comp a) ∘ x) ((l.comp b) ∘ x) := by
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n
    · simp only [Function.comp_apply, Fin.append_left]; rfl
    · simp only [Function.comp_apply, Fin.append_right]; rfl
  rw [e, map_mul]
  rfl

def fin_double_equiv_bool_prod_fin (g : ℕ) : Fin (g + g) ≃ Bool × Fin g :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm

theorem append_cond_algHom_comp (a b : F →ₐ[dual_algebraic_closure_Q] Φ) (u v : Fin g → F) :
    (fun n => (cond (fin_double_equiv_bool_prod_fin g n).1 b a) (cond (fin_double_equiv_bool_prod_fin g n).1 v u (fin_double_equiv_bool_prod_fin g n).2)) =
      Fin.append (a ∘ u) (b ∘ v) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [fin_double_equiv_bool_prod_fin, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [fin_double_equiv_bool_prod_fin, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem append_same_vector_algHom_comp (a b : F →ₐ[dual_algebraic_closure_Q] Φ) (x : Fin g → F) :
    (fun n => (cond (fin_double_equiv_bool_prod_fin g n).1 b a) (x (fin_double_equiv_bool_prod_fin g n).2)) = Fin.append (a ∘ x) (b ∘ x) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [fin_double_equiv_bool_prod_fin, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [fin_double_equiv_bool_prod_fin, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem independence_preserved_under_composition_valuation_independence_main_theorems {a : F →ₐ[dual_algebraic_closure_Q] Φ} {b : F →ₐ[dual_algebraic_closure_Q] Φ} (ι : F →ₐ[dual_algebraic_closure_Q] F) (h : preserves_linear_independence_valuation_independence_main_theorems a b) :
    preserves_linear_independence_valuation_independence_main_theorems (a.comp ι) b := fun n y hy =>
  h n (ι ∘ y) (hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))

theorem linear_independent_from_relation {a b : F →ₐ[dual_algebraic_closure_Q] Φ} (h : preserves_linear_independence_valuation_independence_main_theorems a b) {n : ℕ} {y : Fin n → F}
    (hy : LinearIndependent dual_algebraic_closure_Q y) :
    LinearIndependent (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range b)) (a ∘ y) := by
  letI := (b : F →+* Φ).toAlgebra
  have h' := h n y hy
  rw [Fintype.linearIndependent_iff] at h' ⊢
  intro c hc i
  have hle : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range b) ≤ b.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  choose f hf using fun j => AlgHom.mem_fieldRange.1 (hle (c j).2)
  have rational_in_zmultiples_implies_zero := h' f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf] using hc)
  have hi := congrArg b (rational_in_zmultiples_implies_zero i)
  rw [map_zero, hf i] at hi
  exact Subtype.ext hi

theorem conjugate_pairwise_independent (hPL : pi_measure_box) {a b : F →ₐ[dual_algebraic_closure_Q] Φ} (h : dual_algebra_compatibility a b) :
    modular_pairing_condition (E := fun _ : Bool => F) fun j => cond j b a := by
  have hd : preserves_linear_independence_valuation_independence_main_theorems a b := (((hPL F F).2 Φ a b).2.1.1 h).1
  have hd' : preserves_linear_independence_valuation_independence_main_theorems b a := ((hPL F F).2 Φ a b).1 hd
  intro j n y hy
  dsimp only
  cases j
  · have e : (⋃ (j' : Bool) (_ : j' ≠ false), Set.range ⇑(cond j' b a)) = Set.range b := by ext; simp
    rw [e]
    exact linear_independent_from_relation hd hy
  · have e : (⋃ (j' : Bool) (_ : j' ≠ true), Set.range ⇑(cond j' b a)) = Set.range a := by ext; simp
    rw [e]
    exact linear_independent_from_relation hd' hy

theorem adjoin_conjugate_ranges_is_top (hPL : pi_measure_box) {a b : F →ₐ[dual_algebraic_closure_Q] Φ} (h : dual_algebra_compatibility a b) :
    IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j : Bool, Set.range ⇑(cond j b a)) = ⊤ := by
  have e : (⋃ j : Bool, Set.range ⇑(cond j b a)) = Set.range a ∪ Set.range b := by
    ext; simp [Bool.exists_bool]
  rw [e]
  exact (((hPL F F).2 Φ a b).2.1.1 h).2

theorem conjugate_preserves_special_vector_property (hb : algebraic_linear_independence) (ha : linear_disjointness_fubini) (hPL : pi_measure_box) {a b : F →ₐ[dual_algebraic_closure_Q] Φ}
    (h : dual_algebra_compatibility a b) {φ : F} {x : Fin g → F} (hr : is_integral_over_adjoin φ x) :
    is_integral_over_adjoin (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x)) := by
  obtain ⟨hx, hφ, hσ⟩ := hr
  have hB : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q (fun n => (cond (fin_double_equiv_bool_prod_fin g n).1 b a) (x (fin_double_equiv_bool_prod_fin g n).2)) :=
    hb Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (fin_double_equiv_bool_prod_fin g) (fun _ => φ) (fun _ => x)
      (conjugate_pairwise_independent hPL h) (adjoin_conjugate_ranges_is_top hPL h) (fun _ => hx) (fun _ => hφ)
  have hA : ∀ σ : dual_algebraic_closure_Q →+* ℂ, (∀ _ : Bool, dual_min_weight σ φ x < ⊤) →
      dual_min_weight σ (∏ j : Bool, (cond j b a) φ) (fun n => (cond (fin_double_equiv_bool_prod_fin g n).1 b a) (x (fin_double_equiv_bool_prod_fin g n).2)) =
        ∏ _j : Bool, dual_min_weight σ φ x :=
    ha Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (fin_double_equiv_bool_prod_fin g) (fun _ => φ) (fun _ => x)
      (conjugate_pairwise_independent hPL h) (adjoin_conjugate_ranges_is_top hPL h) (fun _ => hx) (fun _ => hφ)
  rw [append_same_vector_algHom_comp] at hB hA
  have e : a φ * b φ = ∏ j : Bool, (cond j b a) φ := by simp [Fintype.prod_bool, mul_comm]
  refine ⟨hB, mul_ne_zero ((map_ne_zero a).2 hφ) ((map_ne_zero b).2 hφ), fun σ => ?_⟩
  rw [e, hA σ fun _ => (hσ σ).2, Fintype.prod_bool]
  exact ⟨ENNReal.mul_pos (hσ σ).1.ne' (hσ σ).1.ne', ENNReal.mul_lt_top (hσ σ).2 (hσ σ).2⟩

theorem conjugate_scaling_identity (abs_fp_eq_fp : dual_kaehler_differential_transfer) {φ : F} {x : Fin g → F} (hx : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q x) (hφ : φ ≠ 0)
    {ι : F →ₐ[dual_algebraic_closure_Q] F} {k : F} (hk : eval_2 dual_algebraic_closure_Q (ι φ) (ι ∘ x) = eval_2 dual_algebraic_closure_Q k x) (α β : F →ₐ[dual_algebraic_closure_Q] Φ) :
    wedge_product_def α (β.comp ι) φ x = β (k / φ) • wedge_product_def α β φ x := by
  have hP : eval_2 dual_algebraic_closure_Q (∏ j : Bool, (cond j β α) (cond j k φ))
      (fun n => (cond (fin_double_equiv_bool_prod_fin g n).1 β α) (x (fin_double_equiv_bool_prod_fin g n).2)) =
      eval_2 dual_algebraic_closure_Q (∏ j : Bool, (cond j β α) (cond j (ι φ) φ))
        (fun n => (cond (fin_double_equiv_bool_prod_fin g n).1 β α) (cond (fin_double_equiv_bool_prod_fin g n).1 (ι ∘ x) x (fin_double_equiv_bool_prod_fin g n).2)) :=
    abs_fp_eq_fp Bool (fun _ => F) Φ (fun j => cond j β α) g (g + g) (fin_double_equiv_bool_prod_fin g) (fun j => cond j k φ)
      (fun j => cond j (ι φ) φ) (fun _ => x) (fun j => cond j (ι ∘ x) x) (fun _ => hx)
      (fun j => by cases j; exacts [rfl, hk.symm])
  rw [append_same_vector_algHom_comp, append_cond_algHom_comp] at hP
  simp only [Fintype.prod_bool, cond_true, cond_false] at hP
  have hβ : β k = β (k / φ) * β φ := by rw [← map_mul, div_mul_cancel₀ k hφ]
  change eval_2 dual_algebraic_closure_Q (α φ * β (ι φ)) (Fin.append (α ∘ x) (β ∘ (ι ∘ x))) = _
  rw [mul_comm, ← hP, hβ, wedge_product_def, ← dual_map_scalar_mul]
  congr 1
  ring

end quotient_map_properties

open quotient_map_properties in
public theorem main_theorem_valuation_independence_main_theorems : implication_to_shifted_determinant_invariance := by
  intro hF hPL hT F _ _ G s g φ x Φ _ _ i₁ i₂ φ' x' hr H_product_rule hS
  have hx : dual_algebraic_independent_finite_adjoin dual_algebraic_closure_Q x := hr.1
  have hφ : φ ≠ 0 := hr.2.1
  have hB := hF.dual_frame_determinant_characterization_dual_height_bound_instances
  have hM := hF.dual_wronskian_transfer_dual_height_bound_instances
  obtain ⟨τ, -, hμ, h_product_rule_result⟩ := hT F G s g x F Φ i₁ i₂ (AlgHom.id dual_algebraic_closure_Q F) hx H_product_rule
  rw [AlgHom.comp_id] at h_product_rule_result
  generalize (τ : Φ →ₐ[dual_algebraic_closure_Q] Φ).comp i₁ = μ at hμ h_product_rule_result
  have R₁ := conjugate_preserves_special_vector_property hF.dual_product_independence_statement hF.dual_height_product_identity_statement hPL H_product_rule hr
  have R₂ := conjugate_preserves_special_vector_property hF.dual_product_independence_statement hF.dual_height_product_identity_statement hPL hμ hr
  obtain ⟨c₁, hc₁⟩ := (hS.2.2 _ _).1 R₁
  obtain ⟨c₂, hc₂⟩ := (hS.2.2 _ _).1 R₂
  have P₁ : eval_2 dual_algebraic_closure_Q (i₁ φ * i₂ φ) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) ≠ 0 := witness_nonzero hB R₁.1.1 R₁.2.1
  have c_one_ne_zero : c₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, ← zero_mul (0 : Φ), dual_map_scalar_mul (0 : Φ), zero_smul] at hc₁
    exact P₁ hc₁
  have submodule_eq_x : eval_2 dual_algebraic_closure_Q (μ φ * i₂ φ) (Fin.append (μ ∘ x) (i₂ ∘ x)) =
      eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q Φ (c₂ / c₁) * (i₁ φ * i₂ φ)) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) := by
    rw [hc₂, dual_map_scalar_mul (algebraMap dual_algebraic_closure_Q Φ c₂), dual_map_scalar_mul (algebraMap dual_algebraic_closure_Q Φ (c₂ / c₁)), hc₁,
      dual_map_scalar_mul (algebraMap dual_algebraic_closure_Q Φ c₁), smul_smul, ← map_mul, div_mul_cancel₀ c₂ c_one_ne_zero]
  have carry : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (a b c : F →ₐ[dual_algebraic_closure_Q] Ω), preserves_linear_independence_valuation_independence_main_theorems a b →
      G.pt c = G.pt a + G.pt b → wedge_product_def c b φ x = algebraMap dual_algebraic_closure_Q Ω (c₂ / c₁) • wedge_product_def a b φ x := by
    intro Ω _ _ a b c hd hc
    obtain ⟨l, rfl, rfl⟩ := ((hPL F F).2 Ω a b).2.2 Φ i₁ i₂ H_product_rule hd
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c = l.comp μ := G.injective _ _ (by
      rw [hc, ← G.map_pt l i₁, ← G.map_pt l i₂, ← G.map_pt l μ, h_product_rule_result, map_add])
    subst nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    rw [as_weighted_sum_eval_conjugate_independence l μ i₂ φ x, as_weighted_sum_eval_conjugate_independence l i₁ i₂ φ x]
    exact alg_hom_scalar_congruence hM l _ submodule_eq_x
  obtain ⟨ι, hι⟩ := G.neg
  obtain ⟨k, hk, -⟩ := ((hB dual_algebraic_closure_Q F g x).2.2 hx).1 (eval_2 dual_algebraic_closure_Q (ι φ) (ι ∘ x))
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    rw [← zero_mul (0 : F), dual_map_scalar_mul (0 : F), zero_smul] at hk
    exact witness_nonzero hB (hx.1.map' (ι : F →+* F).injective) ((map_ne_zero ι).2 hφ) hk
  have preserves_independence : preserves_linear_independence_valuation_independence_main_theorems μ i₂ := (((hPL F F).2 Φ μ i₂).2.1.1 hμ).1
  have hd' : preserves_linear_independence_valuation_independence_main_theorems μ (i₂.comp ι) :=
    ((hPL F F).2 Φ (i₂.comp ι) μ).1 (independence_preserved_under_composition_valuation_independence_main_theorems ι (((hPL F F).2 Φ μ i₂).1 preserves_independence))
  have h_witt_cond : G.pt i₁ = G.pt μ + G.pt (i₂.comp ι) := by
    rw [h_product_rule_result, ← G.map_pt i₂ ι, hι, map_neg, G.map_pt i₂ (AlgHom.id dual_algebraic_closure_Q F), AlgHom.comp_id, add_neg_cancel_right]
  have K := carry μ (i₂.comp ι) i₁ hd' h_witt_cond
  rw [conjugate_scaling_identity hF.dual_product_form_multiplicativity_dual_height_bound_instances hx hφ hk i₁ i₂, conjugate_scaling_identity hF.dual_product_form_multiplicativity_dual_height_bound_instances hx hφ hk μ i₂]
    at K
  have key₁ : wedge_product_def μ i₂ φ x = algebraMap dual_algebraic_closure_Q Φ (c₂ / c₁) • wedge_product_def i₁ i₂ φ x :=
    submodule_eq_x.trans (dual_map_scalar_mul _ _ _)
  rw [key₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at K
  have hu : i₂ (k / φ) ≠ 0 := (map_ne_zero i₂).2 (div_ne_zero transition_matrix_existence hφ)
  have hε : c₂ / c₁ * (c₂ / c₁) = 1 := by
    have h0 := (smul_eq_zero.1 K).resolve_right P₁
    have h1 : i₂ (k / φ) * (1 - algebraMap dual_algebraic_closure_Q Φ (c₂ / c₁ * (c₂ / c₁))) = 0 := by
      rw [map_mul, ← h0]; ring
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    exact (algebraMap dual_algebraic_closure_Q Φ).injective (by rw [← h2, map_one])
  refine ⟨hx, hφ, ?_⟩
  intro Ω _ _ a b c hab hc
  show wedge_product_def c b φ x = wedge_product_def a b φ x ∨ wedge_product_def c b φ x = -wedge_product_def a b φ x
  rw [carry a b c (((hPL F F).2 Ω a b).2.1.1 hab).1 hc]
  rcases mul_self_eq_one_iff.1 hε with h | h
  · left; rw [h, map_one, one_smul]
  · right; rw [h, map_neg, map_one, neg_one_smul]

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
