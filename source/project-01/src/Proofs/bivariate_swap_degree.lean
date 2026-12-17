import Mathlib
import Proofs.bivariate_poly_degree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem bivariate_swap_coeff_box_space_evaluation (G : L[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem total_degree_le_iff_coeff_degree_le {G : L[X][X]} {p : ℕ} : bivariate_swap_nat_degree G ≤ p ↔ ∀ j, (G.coeff j).natDegree ≤ p := by
  unfold bivariate_swap_nat_degree
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j N hN
    have := congrArg (fun f : L[X] => f.coeff j) (h N hN)
    simpa [bivariate_swap_coeff_box_space_evaluation] using this
  · intro h N hN
    ext j
    simpa [bivariate_swap_coeff_box_space_evaluation] using h j N hN

theorem total_degree_swap_eq_other_degree (G : L[X][X]) : bivariate_swap_nat_degree (Bivariate.swap G) = bivariate_nat_degree G := by
  simp [bivariate_swap_nat_degree, bivariate_nat_degree, Bivariate.swap_swap_apply]

theorem other_degree_swap_eq_total_degree (G : L[X][X]) : bivariate_nat_degree (Bivariate.swap G) = bivariate_swap_nat_degree G := by
  rfl

theorem bivariate_swap_box {p q : ℕ} {G : L[X][X]} : Bivariate.swap G ∈ box q p ↔ G ∈ box p q := by
  simp only [box, Set.mem_ofPred_eq, total_degree_swap_eq_other_degree, other_degree_swap_eq_total_degree]
  exact And.comm

theorem bivariate_swap_eval_eval (x y : L) (G : L[X][X]) :
    (Bivariate.swap G).evalEval x y = G.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y G
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

theorem bivariate_swap_zero_set {G : L[X][X]} {z : L × L} :
    z ∈ bivariate_zero_set (Bivariate.swap G) ↔ z.swap ∈ bivariate_zero_set G := by
  simp only [bivariate_zero_set, Set.mem_ofPred_eq, bivariate_swap_eval_eval, Prod.fst_swap, Prod.snd_swap]

theorem bivariate_swap_dvd {G H : L[X][X]} : Bivariate.swap G ∣ Bivariate.swap H ↔ G ∣ H := by
  exact map_dvd_iff Bivariate.swap

theorem bivariate_swap_irreducible {m : ℕ} {product_finite_type : L[X][X]} : transcendental_extension_class_derivation_conductor_valuation m (Bivariate.swap product_finite_type) ↔ transcendental_extension_class_derivation_conductor_valuation m product_finite_type := by
  unfold transcendental_extension_class_derivation_conductor_valuation
  rw [total_degree_swap_eq_other_degree, other_degree_swap_eq_total_degree, MulEquiv.irreducible_iff (Bivariate.swap (R := L))]
  tauto

theorem transcendental_extension_class_derivation_conductor_valuation.ne_zero_of_equiv {m : ℕ} {product_finite_type : L[X][X]} (h : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) : product_finite_type ≠ 0 := h.1.ne_zero

theorem nat_deg_x_mul_le (G H : L[X][X]) : bivariate_swap_nat_degree (G * H) ≤ bivariate_swap_nat_degree G + bivariate_swap_nat_degree H := by
  unfold bivariate_swap_nat_degree
  rw [map_mul]
  exact natDegree_mul_le

theorem nat_deg_y_mul_le (G H : L[X][X]) : bivariate_nat_degree (G * H) ≤ bivariate_nat_degree G + bivariate_nat_degree H := by
  exact natDegree_mul_le

theorem nat_deg_x_mul_eq {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : bivariate_swap_nat_degree (G * H) = bivariate_swap_nat_degree G + bivariate_swap_nat_degree H := by
  have hs : ∀ F : L[X][X], F ≠ 0 → Bivariate.swap F ≠ 0 := by
    intro F hF h
    apply hF
    rw [← Bivariate.swap_swap_apply F, h, map_zero]
  unfold bivariate_swap_nat_degree
  rw [map_mul]
  exact natDegree_mul (hs G hG) (hs H hH)

theorem nat_deg_y_mul_eq {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : bivariate_nat_degree (G * H) = bivariate_nat_degree G + bivariate_nat_degree H := by
  exact natDegree_mul hG hH

theorem box_mul_mem {p q p' q' : ℕ} {G H : L[X][X]} (hG : G ∈ box p q) (hH : H ∈ box p' q') :
    G * H ∈ box (p + p') (q + q') := by
  exact ⟨(nat_deg_x_mul_le G H).trans (add_le_add hG.1 hH.1), (nat_deg_y_mul_le G H).trans (add_le_add hG.2 hH.2)⟩

theorem box_superset {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (box p q : Set L[X][X]) ⊆ box p' q' := by
  intro G hG
  exact ⟨hG.1.trans hp, hG.2.trans hq⟩

def box_submodule_box_space_evaluation (p q : ℕ) : Submodule L L[X][X] where
  carrier := box p q
  add_mem' := by
    intro G H hG hH
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (G + H)).natDegree ≤ p
      rw [map_add]
      exact (natDegree_add_le _ _).trans (max_le hG.1 hH.1)
    · exact (natDegree_add_le _ _).trans (max_le hG.2 hH.2)
  zero_mem' := ⟨by simp [bivariate_swap_nat_degree], by simp [bivariate_nat_degree]⟩
  smul_mem' := by
    intro c G hG
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (c • G)).natDegree ≤ p
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans hG.1
    · exact (natDegree_smul_le _ _).trans hG.2

theorem box_submodule_mem_iff {p q : ℕ} {G : L[X][X]} : G ∈ box_submodule_box_space_evaluation p q ↔ G ∈ box p q := Iff.rfl

theorem box_submodule_coe (p q : ℕ) :
    ((box_submodule_box_space_evaluation p q : Submodule L L[X][X]) : Set L[X][X]) = box p q := rfl

noncomputable def coeff_coeff (G : L[X][X]) (i j : ℕ) : L := (G.coeff j).coeff i

theorem coeff_coeff_zero_outside_box {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) {i j : ℕ}
    (h : p < i ∨ q < j) : coeff_coeff G i j = 0 := by
  rcases h with h | h
  · exact coeff_eq_zero_of_natDegree_lt ((total_degree_le_iff_coeff_degree_le.mp hG.1 j).trans_lt h)
  · unfold coeff_coeff
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG.2 h), coeff_zero]

theorem C_in_box {p : ℕ} {f : L[X]} (hf : f.natDegree ≤ p) : (C f : L[X][X]) ∈ box p 0 := by
  refine ⟨?_, by simp [bivariate_nat_degree]⟩
  show (Bivariate.swap (C f)).natDegree ≤ p
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
  exact hf

theorem map_C_mem_box {q : ℕ} {f : L[X]} (hf : f.natDegree ≤ q) : (f.map C : L[X][X]) ∈ box 0 q := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (f.map C)).natDegree ≤ 0
    simp [Bivariate.swap_map_C]
  · show (f.map C).natDegree ≤ q
    rw [natDegree_map_eq_of_injective C_injective]
    exact hf

theorem degreeLT_natDegree_le_box_space_evaluation {f : L[X]} {p : ℕ} (hf : f ∈ degreeLT L (p + 1)) :
    f.natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hf) N (by exact_mod_cast Nat.succ_le_of_lt hN)

theorem ext_coeff_coeff {G H : L[X][X]} (h : ∀ i j, coeff_coeff G i j = coeff_coeff H i j) : G = H := by
  ext j i
  exact h i j

noncomputable def sum_monomial_x (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) : L[X][X] :=
  ∑ nat_log_eval ∈ s, monomial nat_log_eval.2 (monomial nat_log_eval.1 (f nat_log_eval))

theorem coeff_monomial_monomial (b : ℕ × ℕ) (a : L) (i j : ℕ) :
    coeff_coeff (monomial b.2 (monomial b.1 a)) i j = if b = (i, j) then a else 0 := by
  obtain ⟨box_power, box_scalar_multiple⟩ := b
  unfold coeff_coeff
  by_cases h2 : box_scalar_multiple = j <;> by_cases h1 : box_power = i <;> simp [coeff_monomial, h1, h2]

theorem coeff_finsum_support (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (i j : ℕ) :
    coeff_coeff (sum_monomial_x s f) i j = if (i, j) ∈ s then f (i, j) else 0 := by
  have : coeff_coeff (sum_monomial_x s f) i j = ∑ b ∈ s, coeff_coeff (monomial b.2 (monomial b.1 (f b))) i j := by
    unfold coeff_coeff sum_monomial_x
    rw [finsetSum_coeff, finsetSum_coeff]
  rw [this]
  simp only [coeff_monomial_monomial]
  simp

theorem monomial_monomial_in_box {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (a : L) :
    (monomial j (monomial i a) : L[X][X]) ∈ box p q := by
  refine ⟨total_degree_le_iff_coeff_degree_le.mpr fun k => ?_, (natDegree_monomial_le _).trans hj⟩
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans hi
  · simp

theorem finsum_range_in_box {p q : ℕ} (f : ℕ × ℕ → L) :
    sum_monomial_x (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box p q := by
  have : sum_monomial_x (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box_submodule_box_space_evaluation (L := L) p q := by
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact monomial_monomial_in_box (Nat.lt_succ_iff.mp hb.1) (Nat.lt_succ_iff.mp hb.2) _
  exact this

theorem box_eq_finsum_coefficients {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) :
    G = sum_monomial_x (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) (fun nat_log_eval => coeff_coeff G nat_log_eval.1 nat_log_eval.2) := by
  apply ext_coeff_coeff
  intro i j
  rw [coeff_finsum_support]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h
    apply coeff_coeff_zero_outside_box hG
    omega

noncomputable def box_coeff_linear_map (p q : ℕ) : box_submodule_box_space_evaluation (L := L) p q →ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) where
  toFun G := fun nat_log_eval => coeff_coeff (G : L[X][X]) nat_log_eval.1 nat_log_eval.2
  map_add' := by
    intro G H
    funext nat_log_eval
    simp [coeff_coeff]
  map_smul' := by
    intro c G
    funext nat_log_eval
    simp [coeff_coeff]

theorem box_coeff_linear_map_bijective (p q : ℕ) : Function.Bijective (box_coeff_linear_map (L := L) p q) := by
  constructor
  · intro G H h
    apply Subtype.ext
    apply ext_coeff_coeff
    intro i j
    by_cases hij : i ≤ p ∧ j ≤ q
    · have := congrFun h (⟨i, Nat.lt_succ_of_le hij.1⟩, ⟨j, Nat.lt_succ_of_le hij.2⟩)
      exact this
    · have h' : p < i ∨ q < j := by omega
      rw [coeff_coeff_zero_outside_box G.2                h', coeff_coeff_zero_outside_box H.2 h']
  · intro f
    let F : ℕ × ℕ → L := fun nat_log_eval =>
      if h : nat_log_eval.1 < p + 1 ∧ nat_log_eval.2 < q + 1 then f (⟨nat_log_eval.1, h.1⟩, ⟨nat_log_eval.2, h.2⟩) else 0
    refine ⟨⟨sum_monomial_x (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F, finsum_range_in_box F⟩, ?_⟩
    funext nat_log_eval
    have := coeff_finsum_support (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F nat_log_eval.1 nat_log_eval.2
    simp only [box_coeff_linear_map, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
    have h1 : (nat_log_eval.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp nat_log_eval.1.2
    have h2 : (nat_log_eval.2 : ℕ) ≤ q := Nat.lt_succ_iff.mp nat_log_eval.2.2
    simp [F, h1, h2]

noncomputable def box_linear_equiv (p q : ℕ) : box_submodule_box_space_evaluation (L := L) p q ≃ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) :=
  LinearEquiv.ofBijective (box_coeff_linear_map p q) (box_coeff_linear_map_bijective p q)

instance box_finite_dimensional_box_space_evaluation (p q : ℕ) :
    FiniteDimensional L (box_submodule_box_space_evaluation (L := L) p q) :=
  LinearEquiv.finiteDimensional (box_linear_equiv p q).symm

end C

theorem valuation_etale_compatibility (p q : ℕ) : Module.finrank L (C.box_submodule_box_space_evaluation (L := L) p q) = (p + 1) * (q + 1) := by
  rw [LinearEquiv.finrank_eq (C.box_linear_equiv p q), Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

namespace C

theorem span_products_eq_box {ι ι' : Type*} (g : ι → L[X]) (g' : ι' → L[X]) {p q : ℕ}
    (hg : Submodule.span L (Set.range g) = Polynomial.degreeLT L (p + 1))
    (hg' : Submodule.span L (Set.range g') = Polynomial.degreeLT L (q + 1)) :
    Submodule.span L (Set.range fun nat_log_eval : ι × ι' => C (g nat_log_eval.1) * (g' nat_log_eval.2).map C) =
      box_submodule_box_space_evaluation p q := by
  let B : L[X] →ₗ[L] L[X] →ₗ[L] L[X][X] := LinearMap.mk₂ L (fun u v => C u * v.map C)
    (by intros; simp [add_mul])
    (by intro c u v; rw [← Polynomial.smul_C, smul_mul_assoc])
    (by intros; rw [Polynomial.map_add, mul_add])
    (by
      intro c u v
      rw [← mul_smul_comm]
      congr 1
      ext n : 1
      simp [coeff_map, coeff_smul, Polynomial.smul_C])
  have hS : Submodule.span L (Set.range fun nat_log_eval : ι × ι' => C (g nat_log_eval.1) * (g' nat_log_eval.2).map C) =
      Submodule.map₂ B (Submodule.span L (Set.range g)) (Submodule.span L (Set.range g')) := by
    rw [Submodule.map₂_span_span, Set.image2_range]
    rfl
  rw [hS, hg, hg']
  apply le_antisymm
  · rw [Submodule.map₂_le]
    intro u hu v ratio_le_sum_cross
    have := box_mul_mem (C_in_box (degreeLT_natDegree_le_box_space_evaluation hu))
      (map_C_mem_box (degreeLT_natDegree_le_box_space_evaluation ratio_le_sum_cross))
    show C u * v.map C ∈ box p q
    simpa using this
  · intro G hG
    rw [box_eq_finsum_coefficients hG]
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    have h1 : (monomial b.1 (coeff_coeff G b.1 b.2) : L[X]) ∈ degreeLT L (p + 1) := by
      rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hb.1)
    have h2 : ((X : L[X]) ^ b.2) ∈ degreeLT L (q + 1) := by
      rw [mem_degreeLT]
      exact (degree_X_pow_le _).trans_lt (by exact_mod_cast hb.2)
    have := Submodule.apply_mem_map₂ B h1 h2
    convert this using 1
    simp [B, Polynomial.map_pow, C_mul_X_pow_eq_monomial]

theorem eval_map_eval_eq_evalEval (x y : L) (G : L[X][X]) :
    (G.map (evalRingHom x)).eval y = G.evalEval x y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, evalEval_add, hp, hq]
  | monomial n a => simp [Polynomial.evalEval, eval_monomial]

theorem box_vanishing_implies_zero {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (xs Y_sum_component : Finset L)
    (hx : p + 1 ≤ xs.card) (hy : q + 1 ≤ Y_sum_component.card)
    (h : ∀ x ∈ xs, ∀ y ∈ Y_sum_component, G.evalEval x y = 0) : G = 0 := by
  have hcol : ∀ x ∈ xs, G.map (evalRingHom x) = 0 := by
    intro x hx
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Y_sum_component
    · intro y hy
      rw [eval_map_eval_eq_evalEval]
      exact h x hx y hy
    · exact (natDegree_map_le.trans hG.2).trans_lt (by omega)
  ext j i
  have hj : G.coeff j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ xs
    · intro x hx
      have := congrArg (fun P : L[X] => P.coeff j) (hcol x hx)
      simpa [coeff_map] using this
    · exact (total_degree_le_iff_coeff_degree_le.mp hG.1 j).trans_lt (by omega)
  simp [hj]

theorem primitive_map_nonzero {m : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (x : L) :
    product_finite_type.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ product_finite_type := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have : (product_finite_type.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨r, hr⟩ := hdvd
  rcases h_transcendental_cond.1.isUnit_or_isUnit hr with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.mp hu)
  · have h1 := h_transcendental_cond.2.2.2.1
    have : bivariate_nat_degree product_finite_type = 0 := by
      unfold bivariate_nat_degree
      rw [hr, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero x)) hu.ne_zero, natDegree_C,
        natDegree_eq_zero_of_isUnit hu]
    omega

theorem fiber_card_bound_x {m : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (x : L) (Y_sum_component : Finset L)
    (h : ∀ y ∈ Y_sum_component, (x, y) ∈ bivariate_zero_set product_finite_type) : Y_sum_component.card ≤ bivariate_nat_degree product_finite_type := by
  have hP := primitive_map_nonzero h_transcendental_cond x
  have hsub : Y_sum_component.val ⊆ (product_finite_type.map (evalRingHom x)).roots := by
    intro y hy
    rw [mem_roots hP, IsRoot.def, eval_map_eval_eq_evalEval]
    exact h y hy
  exact (card_le_degree_of_subset_roots hsub).trans natDegree_map_le

theorem fiber_card_bound_y {m : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (y : L) (xs : Finset L)
    (h : ∀ x ∈ xs, (x, y) ∈ bivariate_zero_set product_finite_type) : xs.card ≤ bivariate_swap_nat_degree product_finite_type := by
  have := fiber_card_bound_x (bivariate_swap_irreducible.mpr h_transcendental_cond) y xs (fun x hx => by
    rw [bivariate_swap_zero_set]
    exact h x hx)
  rwa [other_degree_swap_eq_total_degree] at this

theorem fiber_of_polynomial_is_finite {m : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (x : L) :
    {y : L | (x, y) ∈ bivariate_zero_set product_finite_type}.Finite := by
  classical
  apply ((product_finite_type.map (evalRingHom x)).roots.toFinset.finite_toSet).subset
  intro y hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (primitive_map_nonzero h_transcendental_cond x), IsRoot.def, eval_map_eval_eq_evalEval]
  exact hy

theorem divisibility_in_box_reduces_degree {product_finite_type G : L[X][X]} (h_transcendental_cond : product_finite_type ≠ 0) {p q : ℕ} (hG : G ∈ box p q)
    (h : product_finite_type ∣ G) : ∃ R ∈ box (p - bivariate_swap_nat_degree product_finite_type) (q - bivariate_nat_degree product_finite_type), G = product_finite_type * R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hR : R = 0
  · subst hR
    exact ⟨0, ⟨by simp [bivariate_swap_nat_degree], by simp [bivariate_nat_degree]⟩, by simp⟩
  · refine ⟨R, ⟨?_, ?_⟩, rfl⟩
    · have := hG.1
      rw [nat_deg_x_mul_eq h_transcendental_cond hR] at this
      show bivariate_swap_nat_degree R ≤ p - bivariate_swap_nat_degree product_finite_type
      omega
    · have := hG.2
      rw [nat_deg_y_mul_eq h_transcendental_cond hR] at this
      show bivariate_nat_degree R ≤ q - bivariate_nat_degree product_finite_type
      omega

end C

end height_comparison_framework
