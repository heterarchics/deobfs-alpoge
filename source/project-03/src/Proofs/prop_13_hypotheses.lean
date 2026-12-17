module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal

public theorem prop_13_hypotheses_chain_public : thirteen_hypothesis_chain_proposition := by
  intro K hP hR _ h_ring hE hC hT hM hW hS hG F _ _ G s g φ x ν m η t inv fin m₀ hν fix hη
  have adjoin_subalgebra : ∀ {v : Valuation F ℝ≥0} {t}, dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t → exists_trivializing_tuple s g v := fun h =>
    ((K.dual_prop_1 F s _ g).2 _ _ h).1.imp fun _ h => h.elim fun _ h => h.1
  have uniq : ∀ {v : Valuation F ℝ≥0} {t t'}, dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t → dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t' →
      t ≤ t' := fun h ⟨_, T, ψ, hT, e, e'⟩ => e' ▸ ((K.dual_prop_1 F s _ g).2 _ _ h).2 T ψ hT.mem e
  refine iSup₂_le fun v' t' => iSup_le fun h' => ENNReal.coe_le_coe.2 ?_
  obtain ⟨𝒞, N, c₁, c₂, norm, ⟨z, char_zero_extension, max⟩, closed⟩ := hM F G s g φ x η v' inv fin (adjoin_subalgebra hη) (adjoin_subalgebra h')
  have symm : ∀ {Φ : Type} [Field Φ] [Algebra dual_algebraic_closure_Q Φ] {a b : F →ₐ[dual_algebraic_closure_Q] Φ}, dual_algebra_compatibility a b → dual_algebra_compatibility b a := fun h => by
    obtain ⟨d, e⟩ := ((hP F F).2 _ _ _).2.1.1 h
    exact ((hP F F).2 _ _ _).2.1.2 ⟨((hP F F).2 _ _ _).1 d, by rwa [Set.union_comm]⟩
  have conv : G.addition_predicate fun _ _ _ a b c => ∀ w, dual_place_compatibility s w → independent_pair_structure s w a b → edge_point w a ∈ 𝒞 → edge_point w b ∈ 𝒞 →
      N (edge_point w a) ≤ N (edge_point w c) ∧ (independent_pair_structure s w c b ↔ N (edge_point w c) = N (edge_point w a)) := by
    intro Φ _ _ a b c p e w hw f ha hb
    obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Φ a b (AlgHom.id _ _) inv.1 p
    rw [G.injective _ c (e'.trans e.symm)] at p'
    obtain ⟨t₃, n₃, h₃⟩ := hC F Φ a b c s w g φ x _ _ p p' inv.1 inv.2.1 (inv.2.2 Φ a b c p e) hw f (norm _ ha) (norm _ hb)
    have n := norm _ (closed Φ a b c p e w hw f ha hb)
    rwa [le_antisymm (uniq n₃ n) (uniq n n₃)] at h₃
  have swap : G.addition_predicate fun _ _ _ a b c => ∀ w, dual_place_compatibility s w → independent_pair_structure s w a b → edge_point w a ∈ 𝒞 → edge_point w b = z →
      N z ≤ N (edge_point w c) ∧ independent_pair_structure s w c a := by
    intro Φ _ _ a b c p e w hw f ha hb
    have := conv Φ b a c (symm p) (e.trans (add_comm _ _)) w hw (‹symmetric_valuation_condition› F F Φ a b s w ((hR Φ s w).1 hw) f).1
      (hb ▸ char_zero_extension) ha
    rw [hb] at this
    exact ⟨this.1, this.2.2 (le_antisymm (max _ (closed Φ a b c p e w hw f ha (hb ▸ char_zero_extension))) this.1)⟩
  obtain ⟨Φ, _, _, a, b, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨c, e, -⟩ := G.add a b (((hP F F).2 _ _ _).2.1.1 p).1
  obtain ⟨w, weak, q_coeff_base, bound_n_H, f⟩ := hE F F Φ a b s g η z p (adjoin_subalgebra hη) ((hR F s z).1 (norm z char_zero_extension).1)
  have hw : dual_place_compatibility s w := (h_ring F F Φ a b s w weak g p (q_coeff_base ▸ adjoin_subalgebra hη) f).2 (bound_n_H ▸ (norm z char_zero_extension).1)
  have cc := closed Φ a b c p e w hw f (q_coeff_base ▸ c₁) (bound_n_H ▸ char_zero_extension)
  have free : independent_pair_structure s w c b := by
    by_contra no
    obtain ⟨Ω, _, _, w₀, l, l', h_omega_2, e₁, e₂, matrix_dim, of_target, y, hy⟩ :=
      hW F Φ a b c s w g p weak f (q_coeff_base ▸ adjoin_subalgebra hη) (adjoin_subalgebra (norm _ cc)) no
    have al : ∀ (k : Φ →ₐ[dual_algebraic_closure_Q] Ω) (d : F →ₐ[dual_algebraic_closure_Q] Φ), edge_point w₀ k = w → edge_point w₀ (k.comp d) = edge_point w d :=
      fun k d h => h ▸ rfl
    have small := hS F G s g Ω w₀ (l.comp c) (l'.comp c) z h_omega_2 ((al _ _ e₂).trans (al _ _ e₁).symm)
      (al _ c e₁ ▸ adjoin_subalgebra (norm _ cc)) (adjoin_subalgebra (norm z char_zero_extension)) (fun y h => of_target y (e₁ ▸ h)) fun Ψ _ _ a' b' c' p' e' u hu f' ha hb =>
        have mv_poly_add_coeff : edge_point u a' ∈ 𝒞 := by rwa [ha, al _ c e₁]
        ⟨(swap Ψ a' b' c' p' e' u hu f' mv_poly_add_coeff hb).2, adjoin_subalgebra (norm _ (closed Ψ a' b' c' p' e' u hu f' mv_poly_add_coeff (hb ▸ char_zero_extension)))⟩
    rw [← G.map_pt, ← G.map_pt, e, map_add, map_add, G.map_pt, G.map_pt, G.map_pt, G.map_pt, matrix_dim,
      add_sub_add_right_eq_sub] at small
    exact hG F G s g Ω w₀ (l.comp a) (l'.comp a) ν m η m₀ hν fix (adjoin_subalgebra hη) ((al _ _ e₁).trans q_coeff_base)
      ((al _ _ e₂).trans q_coeff_base) small y hy
  have eq := (conv Φ a b c p e w hw f (q_coeff_base ▸ c₁) (bound_n_H ▸ char_zero_extension)).2.1 free
  rw [q_coeff_base] at eq
  exact (uniq h' (norm _ c₂)).trans ((max _ c₂).trans (((swap Φ a b c p e w hw f (q_coeff_base ▸ c₁) bound_n_H).1.trans eq.le).trans
    (uniq (norm _ c₁) hη)))

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
