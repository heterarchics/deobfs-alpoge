module
public import Proofs.subspace_theorem_height
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding smooth_proper_scheme_over_field

namespace lift_preserves_property_3

theorem eval_vanishes_monotone {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem val_inv_of_unit {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [pointed_stalk_hom.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

theorem bound_monotone_in_exponent_schwarz_lemma_height_bounds (hL : norm_axioms) {F : Type} [Field F] [NumberField F] (w : surjective_valuation_structure F)
    {a b : ℕ} (h : a ≤ b) : w.bound (factorial_as_pos_nat_cone_fundamental_theory a) ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory b) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have hc₀ : 0 < c :=
    Nat.pos_of_ne_zero fun h₀ => (Nat.factorial_pos b).ne' (by rw [hc, h₀, mul_zero])
  have hN : factorial_as_pos_nat_cone_fundamental_theory b = factorial_as_pos_nat_cone_fundamental_theory a * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w (factorial_as_pos_nat_cone_fundamental_theory a) ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem exists_index_all_entries_in_subring (hC : valuation_subring_point_existence) {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k}
    {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (O : ValuationSubring V.K) (hO : ∀ c : ℚ, (c : V.K) ∈ O) :
    ∃ i, ∀ j, 𝒜.t i j ∈ O := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    rationals_and_elements_in_valuation_subring.adjoin_subset_intermediate_field (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, fun j => hx _ ((𝒜.variable_inclusion_map_substitution_polynomial_construction i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

abbrev cone_mk {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) :
    alg_indep_data_algebraic_independence_bounding where
  K := V.K
  τ := Fin V.dim
  y := 𝒜.τ
  indep := 𝒜.independent

theorem pair_size_bound {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s) :
    V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

end lift_preserves_property_3

open lift_preserves_property_3 in
theorem main_theorem_prop_implication_i : lift_preserves_property_3 := by
  intro hL hC G G' hGG' hS hT hP g k _ _ V q s 𝒜 hsize F _ _ _ P h_product_bound_2
  obtain ⟨hG, hG'⟩ := hGG'
  have hmono := Function.monotone_iterate_of_id_le (monotone_growth_bound hG)
  have h₁ : g ≤ G g := monotone_growth_bound hG g
  have h₂ : G g ≤ G (G g) := monotone_growth_bound hG _
  have h₃ : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99) g).trans (hG' g)
  have h₄ : G (G (G g)) ≤ G' g := (hmono (by norm_num : 3 ≤ 99) g).trans (hG' g)
  have hqs : q + s ≤ g := hsize.1
  obtain ⟨z, element_in_b, hz⟩ := hP k V q s 𝒜 F P (h_product_bound_2 0)
  have bounded_dep_iter7 : 𝒜.size_bound_class (G (G g)) :=
    ⟨hsize.1.trans (h₁.trans h₂), fun i j => eval_vanishes_monotone (h₁.trans h₂) (hsize.2 i j)⟩
  rcases hz _ bounded_dep_iter7 with hex | hgen
  · exact Or.inl (eval_vanishes_monotone h₄ hex)
  refine Or.inr fun w i h_w_lt_one j => ?_
  have : Nonempty (Fin s) := ⟨j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (P.extend_eval_to_K (𝒜.t i j))
  have hinv : ∀ i, bounded_dependence_with_constant (G g) 𝒜.τ (𝒜.t i (φ i))⁻¹ := fun i =>
    (hS.1 (cone_mk 𝒜) g _ _ (hsize.2 i (φ i)) (hsize.2 i (φ i))).2.2.2.1
  have hcard : Fintype.card (Fin V.dim) ≤ G g := by
    simpa using (pair_size_bound 𝒜).trans (by omega : s ≤ g) |>.trans h₁
  obtain ⟨i₀, hi₀⟩ := hT (cone_mk 𝒜) (G g) Empty (Fin (q + 1)) Empty.elim (fun i => (𝒜.t i (φ i))⁻¹)
    ⟨hcard, by simp, fun l => l.elim⟩
    ⟨hcard, by simpa using (by have := j.2; omega : q + 1 ≤ g).trans h₁, hinv⟩
    (fun O hO => by
      obtain ⟨i, hi⟩ := exists_index_all_entries_in_subring hC 𝒜 O hO.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (𝒜.t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi _)
      calc (1 : _) = O.valuation (𝒜.t i (φ i) * (𝒜.t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (𝒜.ne_zero i (φ i)), map_one]
        _ = O.valuation (𝒜.t i (φ i)) * O.valuation (𝒜.t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (𝒜.t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    F z w hgen (fun i => i.elim)
  have hB : 1 ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory (G (G g))) := ((hL F).2.1 w _ 1).1
  have complex_sign_to_zmod2 : z.val (𝒜.t i₀ (φ i₀))⁻¹ = (z.val (𝒜.t i₀ (φ i₀)))⁻¹ :=
    val_inv_of_unit z (hgen _ (eval_vanishes_monotone (h₁.trans h₂) (hsize.2 i₀ (φ i₀))))
      (hgen _ (eval_vanishes_monotone h₂ (hinv i₀))) (𝒜.ne_zero i₀ (φ i₀))
  have hmax : w.norm (P.extend_eval_to_K (𝒜.t i₀ (φ i₀))) ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory (G (G g))) := by
    obtain ⟨-, h_inv_weight_norm, house_nonneg_house_function_and_theta_polynomials, -⟩ := (hL F).1 w (P.extend_eval_to_K (𝒜.t i₀ (φ i₀))) 0
    rw [complex_sign_to_zmod2, element_in_b, h_inv_weight_norm] at hi₀
    rcases house_nonneg_house_function_and_theta_polynomials.eq_or_lt with h0 | hpos
    · rw [← h0]; exact zero_le_one.trans hB
    · rwa [← div_eq_mul_inv, one_le_div hpos] at hi₀
  exact (h_w_lt_one.2 i₀ (h_product_bound_2 i₀) _ hB (fun j => (hφ i₀ j).trans hmax) j).trans
    (bound_monotone_in_exponent_schwarz_lemma_height_bounds hL w h₃)

end bounded_height_framework.distance_completeness
