import Mathlib
import Proofs.place_valuation_weight
import Proofs.twisted_linear_map_dim

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

namespace C

section Helpers

variable {L : Type} [Field L]

noncomputable def eval_eval_linear_map : L[X][X] →ₗ[L] (L × L → L) where
  toFun G := height_comparison_framework.ev G
  map_add' G H := by
    funext z
    exact evalEval_add _ _ G H
  map_smul' c G := by
    funext z
    simp [height_comparison_framework.ev, evalEval_smul]

theorem eval_eval_linear_map_apply (G : L[X][X]) : eval_eval_linear_map G = height_comparison_framework.ev G := rfl

theorem box_as_map_of_eval_eval (p q : ℕ) : height_comparison_framework.span_evals_box L p q = (box_submodule_box_space_evaluation (L := L) p q).map eval_eval_linear_map := by
  unfold height_comparison_framework.span_evals_box
  have : (height_comparison_framework.ev '' (box p q : Set L[X][X])) =
      (eval_eval_linear_map : L[X][X] →ₗ[L] (L × L → L)) '' ((box_submodule_box_space_evaluation (L := L) p q : Set L[X][X])) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]

theorem box_membership_characterization_box_space_evaluation {p q : ℕ} {φ : L × L → L} :
    φ ∈ height_comparison_framework.span_evals_box L p q ↔ ∃ G ∈ box p q, height_comparison_framework.ev G = φ := by
  rw [box_as_map_of_eval_eval, Submodule.mem_map]
  exact Iff.rfl

theorem vanishing_set_dim_formula (Z : Finset (L × L)) (p q : ℕ) :
    height_comparison_framework.rank_in_subset (height_comparison_framework.span_evals_box L p q) Z = Module.finrank L (box_submodule_image (Z : Set (L × L)) p q) := by
  unfold height_comparison_framework.rank_in_subset
  rw [box_as_map_of_eval_eval, ← Submodule.map_comp]
  rfl

theorem independent_set_rank_formula (S : Set (L × L)) (p q : ℕ)
    (h : ∀ G ∈ box p q, (∀ z ∈ S, G.evalEval z.1 z.2 = 0) → G = 0) :
    Module.finrank L (box_submodule_image S p q) = (p + 1) * (q + 1) := by
  obtain ⟨T, hT, hrange⟩ : ∃ T : box_submodule_box_space_evaluation (L := L) p q →ₗ[L] (S → L),
      (∀ G, T G = derivation_eval_on_basis S (G : L[X][X])) ∧ LinearMap.range T = box_submodule_image S p q :=
    ⟨(derivation_eval_on_basis S).comp (box_submodule_box_space_evaluation p q).subtype, fun G => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact h G (box_submodule_mem_iff.mp G.2) (fun z hz => by
      have := congrFun hG ⟨z, hz⟩
      rw [hT] at this
      exact this)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, height_comparison_framework.valuation_etale_compatibility]

theorem eval_eval_swap_decomposition (G : L[X][X]) (x y : L) :
    G.evalEval x y = ((Bivariate.swap G).map (evalRingHom y)).eval x := by
  rw [eval_map_eval_eq_evalEval, bivariate_swap_eval_eval]

theorem swap_eval_nat_degree_bound (G : L[X][X]) (y : L) :
    ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ bivariate_swap_nat_degree G :=
  natDegree_map_le

theorem fiber_rank_formula {p q : ℕ} (A : Finset L) (hA : p < A.card) (y : L) :
    Module.finrank L (box_submodule_image ((A ×ˢ {y} : Finset (L × L)) : Set (L × L)) p q) = p + 1 := by
  set S : Set (L × L) := ((A ×ˢ {y} : Finset (L × L)) : Set (L × L))
  obtain ⟨T, hT, hrange⟩ : ∃ T : degreeLT L (p + 1) →ₗ[L] (S → L),
      (∀ g, T g = derivation_eval_on_basis S (C (g : L[X]))) ∧
        LinearMap.range T = (degreeLT L (p + 1)).map ((derivation_eval_on_basis S).comp constant_to_poly_linear_map) :=
    ⟨((derivation_eval_on_basis S).comp constant_to_poly_linear_map).comp (degreeLT L (p + 1)).subtype, fun g => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]⟩
  have hS : ∀ z ∈ S, z.2 = y ∧ z.1 ∈ A := by
    intro z hz
    simp only [S, Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe,
      Set.mem_singleton_iff] at hz
    exact ⟨hz.2, hz.1⟩
  have heq : box_submodule_image S p q = (degreeLT L (p + 1)).map ((derivation_eval_on_basis S).comp constant_to_poly_linear_map) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨(Bivariate.swap G).map (evalRingHom y), ?_, ?_⟩
      · rw [mem_degreeLT]
        have hd : ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ p :=
          (swap_eval_nat_degree_bound G y).trans (box_submodule_mem_iff.mp hG).1
        exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
      · funext z
        obtain ⟨hz2, -⟩ := hS z z.2
        show (C ((Bivariate.swap G).map (evalRingHom y))).evalEval (z : L × L).1 (z : L × L).2 =
          G.evalEval (z : L × L).1 (z : L × L).2
        rw [evalEval_C, eval_eval_swap_decomposition G _ _, hz2]
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨C g, ?_, rfl⟩
      exact box_superset le_rfl (Nat.zero_le q) (C_in_box (degreeLT_natDegree_le_box_space_evaluation hg))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
    · intro x hx
      have hxS : (x, y) ∈ S := by
        simp [S, hx]
      have := congrFun hg ⟨(x, y), hxS⟩
      rw [hT] at this
      change (C (g : L[X])).evalEval x y = 0 at this
      rwa [evalEval_C] at this
    · exact (degreeLT_natDegree_le_box_space_evaluation g.2).trans_lt hA
  rw [heq, ← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv L (p + 1)).finrank_eq, Module.finrank_fin_fun]

end Helpers

theorem box_properties_main_result : height_comparison_framework.compatible_valuation_family_structure.box_properties := by
  intro L _ p q p' q' G H
  refine ⟨fun hG hH => box_mul_mem hG hH, fun hG hH => (box_submodule_box_space_evaluation p q).add_mem hG hH,
    fun c hG => (box_submodule_box_space_evaluation p q).smul_mem c hG, bivariate_swap_box.symm,
    fun hG hH => ⟨nat_deg_x_mul_eq hG hH, nat_deg_y_mul_eq hG hH⟩,
    ⟨fun h => ⟨h.2, total_degree_le_iff_coeff_degree_le.mp h.1⟩, fun h => ⟨total_degree_le_iff_coeff_degree_le.mpr h.2, h.1⟩⟩,
    fun z => bivariate_swap_eval_eval _ _ G, total_degree_swap_eq_other_degree G, other_degree_swap_eq_total_degree G, fun m h => bivariate_swap_irreducible.mpr h, ?_,
    fun φ => box_membership_characterization_box_space_evaluation⟩
  have : Submodule.span L (box p q : Set L[X][X]) = box_submodule_box_space_evaluation p q :=
    Submodule.span_eq (box_submodule_box_space_evaluation p q)
  rw [this, height_comparison_framework.valuation_etale_compatibility]

theorem fiber_nonvanishing_and_roots_property : height_comparison_framework.compatible_valuation_family_structure.fiber_nonvanishing_and_roots := by
  intro L _ m product_finite_type x h_transcendental_cond
  classical
  have kernel_nonzero : height_comparison_framework.ef product_finite_type x ≠ 0 := primitive_map_nonzero h_transcendental_cond x
  refine ⟨kernel_nonzero, ?_, ?_⟩
  · unfold height_comparison_framework.cone_set
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  · intro y
    unfold height_comparison_framework.cone_set
    simp only [Multiset.mem_toFinset]
    rw [mem_roots kernel_nonzero, IsRoot.def]
    exact eval_map_eval_eq_evalEval x y product_finite_type ▸ Iff.rfl

theorem grid_vanishing_and_interpolation_property : height_comparison_framework.compatible_valuation_family_structure.grid_vanishing_and_interpolation := by
  intro L _ p q A B hA
  refine ⟨fun hB => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · intro G hG h
    exact box_vanishing_implies_zero hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))
  · rw [vanishing_set_dim_formula]
    apply independent_set_rank_formula
    intro G hG h
    exact box_vanishing_implies_zero hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (by
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨hx, hy⟩))
  · rw [vanishing_set_dim_formula]
    exact fiber_rank_formula A hA y
  · intro G hG h x
    have hg : (Bivariate.swap G).map (evalRingHom y) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
      · intro x' hx'
        rw [← eval_eval_swap_decomposition]
        exact h x' hx'
      · exact ((swap_eval_nat_degree_bound G y).trans hG.1).trans_lt hA
    show G.evalEval x y = 0
    rw [eval_eval_swap_decomposition, hg, eval_zero]

theorem tensor_product_span_property : height_comparison_framework.compatible_valuation_family_structure.tensor_product_span := by
  intro L ι _ k g g' hg hg'
  rw [box_as_map_of_eval_eval, ← span_products_eq_box g g' hg hg', Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a z
  simp [eval_eval_linear_map_apply, height_comparison_framework.ev, evalEval_mul, evalEval_C, evalEval_map_C]

end C

theorem C.mod3_specialization_unconditional_height_comparison_framework : height_comparison_framework.compatible_valuation_family_structure.spectrum_map_composition := by
  intro L W _ _ _ _ product_finite_type p q ψ h_transcendental_cond hp hq hps hW
  refine height_comparison_framework.spectrum_map_composition h_transcendental_cond hp hq ψ hps ?_
  have hYX : (p + 1 - bivariate_swap_nat_degree product_finite_type) * (q + 1 - bivariate_nat_degree product_finite_type) ≤ (p + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  generalize (p + 1) * (q + 1) = X at hW hYX ⊢
  generalize (p + 1 - bivariate_swap_nat_degree product_finite_type) * (q + 1 - bivariate_nat_degree product_finite_type) = Y at hW hYX ⊢
  generalize Module.finrank L W = F at hW ⊢
  omega

theorem C.eigenvalue_invariance_of_set_property : height_comparison_framework.compatible_valuation_family_structure.galois_ring_of_integers := by
  intro L _ m p q product_finite_type G Z h_transcendental_cond hG hdvd morphism_evaluation_at_points
  exact height_comparison_framework.galois_ring_of_integers h_transcendental_cond hG hdvd Z morphism_evaluation_at_points

theorem C.subspace_relation_preservation_property : height_comparison_framework.compatible_valuation_family_structure.ring_hom_commutes := by
  intro L _ m k product_finite_type Z h_transcendental_cond hk morphism_evaluation_at_points hcard
  have h := (height_comparison_framework.ring_hom_commutes h_transcendental_cond (Z := (Z : Set (L × L))) (fun z hz => morphism_evaluation_at_points z hz) Z subset_rfl hcard hk).2
  have hab : bivariate_swap_nat_degree product_finite_type * bivariate_nat_degree product_finite_type ≤ (bivariate_swap_nat_degree product_finite_type + bivariate_nat_degree product_finite_type) * (k + 1) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by have := h_transcendental_cond.2.2.2.2; omega)
  rw [C.vanishing_set_dim_formula, h]
  exact Nat.sub_add_cancel hab

end height_comparison_framework
