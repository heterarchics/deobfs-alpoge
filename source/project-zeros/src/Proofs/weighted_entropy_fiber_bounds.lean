module

public import Auxiliary.multilinear_expansion_bounds

@[expose] public section

open Finset cone_color_count place_type_measure_minkowski_constructions

namespace entropy_decomposition_determinant.main_implication_framework

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

structure weak_weight_structure (φ : indexed_function K V → ℝ) (𝒲 : Set (indexed_function K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (mk_indexed_function (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f w.1.f)) ≤ w.2

noncomputable def lift (φ : indexed_function K V → ℝ) (𝒲 : Set (indexed_function K (V ⊕ J) × ℝ)) (U : indexed_function K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (mk_indexed_function (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f (of_product U.f w.1.f))) / w.2}

variable {φ : indexed_function K V → ℝ} {𝒲 : Set (indexed_function K (V ⊕ J) × ℝ)}

private lemma cone_one_f (y : V ⊕ J → Unit) : (1 : indexed_function K (V ⊕ J)).f y = 1 := rfl

private lemma cone_mul_f (S T : indexed_function K (V ⊕ J)) : (S * T).f = of_product S.f T.f := rfl

theorem weak_weight_structure.small (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (U : indexed_function K (V ⊕ J)) (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (mk_indexed_function (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f (of_product U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := expansion_preserves_relation ((hU.mul (approximation_data_structure_inner_product_convergence.norm_self_le w.1.f)).trans
    (approximation_data_structure_inner_product_convergence.sub' (fun _ z => z.2) fun x => one_mul _)) f
  (h.lift_to_power hf).trans (hw.le w hm f')

theorem weak_weight_structure.general_fiber_bound (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (U : indexed_function K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (mk_indexed_function (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f (of_product U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.sum_beta_bound
      (fun y => multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f (of_product (fun x => if x = y then U.f y else 0) w.1.f))
      (fun x => by simp only [multilinear_expansion_multilinear_expansion_and_weighted_bounds_3, of_product]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y => hw.small h (mk_indexed_function fun x => if x = y then U.f y else 0)
        (delta_cone_dominates U.f y (1 : indexed_function K (V ⊕ J)).f (fun _ => ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma cyclic_permutation (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) {X : Type} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : approximation_data_structure_inner_product_convergence S (of_product U.f w.1.f)) (f : J → X → K) : φ (mk_indexed_function (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := expansion_preserves_relation hS f; (h.lift_to_power hf).trans (hw.general_fiber_bound h U hm f')

theorem weak_weight_structure.lift_le_of_uniform_bound (hw : weak_weight_structure φ 𝒲) (U : indexed_function K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (mk_indexed_function (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f (of_product U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

theorem weak_weight_structure.lift_is_valuation (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) : subadditive_monotone_functional (lift φ 𝒲) :=
  ⟨fun S T hST => hw.lift_le_of_uniform_bound S fun w hm => cyclic_permutation hw h T hm (hST.mul (approximation_data_structure_inner_product_convergence.norm_self_le _)),
    fun X _ F G => hw.lift_le_of_uniform_bound _ fun w hm f => ((h.lift_to_power (approximation_data_structure_inner_product_convergence.sub' (fun _ x => x) fun x => by
      simp [multilinear_expansion_multilinear_expansion_and_weighted_bounds_3, of_product, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.general_fiber_bound h (mk_indexed_function F) hm f) (hw.general_fiber_bound h (mk_indexed_function G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ => le_antisymm (hw.lift_le_of_uniform_bound _ fun w hm f => by
      simp [show multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f (of_product 0 w.1.f) = 0 from funext fun _ => by simp [multilinear_expansion_multilinear_expansion_and_weighted_bounds_3, of_product], h.zero])
      (by simpa using (h.tosubadditive_monotone_functional.s_nonneg _).trans
            (hw.general_fiber_bound h (mk_indexed_function (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem weak_weight_structure.lift_of_unit_is_one (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.lift_le_of_uniform_bound 1 fun w hm f => (hw.small h 1 (approximation_data_structure_inner_product_convergence.norm_self_le _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.one_le_of_nonzero_T _ (fun _ => ((), ())) (by
    simp [multilinear_expansion_multilinear_expansion_and_weighted_bounds_3, of_product, cone_one_f, show Fintype.card (1 : indexed_function K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.general_fiber_bound h 1 hw.one fun _ _ => 1)

theorem weak_weight_structure.lift_scalar_mul_bound (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) {w} (hm : w ∈ 𝒲) (U : indexed_function K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.lift_le_of_uniform_bound _ fun w' hm' f => (cyclic_permutation hw h (1 * U) (hw.mul w hm w' hm')
    (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (((), z.1.2), z.1.1, z.2)) fun x => by simp only [of_product, cone_mul_f, cone_one_f]; ring)
    f).trans_eq (by dsimp only; ring)

theorem weak_weight_structure.lift_embedding_mul_upper_bound (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (T : indexed_function K V) (U : indexed_function K (V ⊕ J)) :
    lift φ 𝒲 (mk_indexed_function (restrict_to_left_component J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.lift_le_of_uniform_bound _ fun w hm f => by
    obtain ⟨f', hf⟩ := expansion_preserves_relation (S := of_product (mk_indexed_function (restrict_to_left_component J T.f) * U).f w.1.f)
      (T := of_product (restrict_to_left_component J T.f) (of_product (1 * U).f w.1.f))
      (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (z.1.1, ((), z.1.2), z.2)) fun x => by
        simp only [of_product, cone_mul_f, cone_one_f, restrict_to_left_component]; ring) f
    rw [expansion_mixed_product] at hf
    exact (h.lift_to_power hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.general_fiber_bound h (1 * U) hm _)
      (h.tosubadditive_monotone_functional.s_nonneg T)).trans_eq (mul_assoc ..).symm)

theorem weak_weight_structure.lift_embedding_mul_lower_bound (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (T : indexed_function K V) (U : indexed_function K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (mk_indexed_function (restrict_to_left_component J T.f) * U) := by
  classical
  rcases (h.tosubadditive_monotone_functional.s_nonneg T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.lift_is_valuation h).s_nonneg _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 =>
    h0.ne' (show φ (mk_indexed_function T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.lift_le_of_uniform_bound _ fun w hm f => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s => if s.1 = t default then f j s.2 else 0
  rw [show of_product T.f (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f (of_product (1 * U).f w.1.f)) = multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 F (of_product (restrict_to_left_component J T.f) (of_product (1 * U).f w.1.f)) by
    rw [expansion_mixed_product]; congr 2; ext j u; simp [F]]
  exact cyclic_permutation hw h _ hm (approximation_data_structure_inner_product_convergence.sub' (fun _ z => ((z.1, z.2.1.2), z.2.2)) fun x => by
    simp only [of_product, cone_mul_f, cone_one_f, restrict_to_left_component]; ring) F

theorem weak_weight_structure.order_dual_separating_function (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) : ∃ φ' : indexed_function K (V ⊕ J) → ℝ, multiplicative_submultiplicative φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : indexed_function K V, φ' (mk_indexed_function (restrict_to_left_component J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.lift_is_valuation h).q0_pow_2b_minus_1 (hw.lift_of_unit_is_one h)
    ((Set.range fun w : 𝒲 => (1, w.1.1, w.1.2, 1)) ∪
      Set.range (fun T => (φ T, 1, 1, mk_indexed_function (restrict_to_left_component J T.f))) ∪
      Set.range fun T => (1, mk_indexed_function (restrict_to_left_component J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.lift_scalar_mul_bound h hm U
      · simpa using hw.lift_embedding_mul_lower_bound h T U
      · simpa using hw.lift_embedding_mul_upper_bound h T U)
  exact ⟨φ', h', fun w hm => by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T =>
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem bilinear_map_property {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) :
    approximation_data_structure_inner_product_convergence (restrict_to_left_component J (multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 f W)) W := by
  classical
  refine ⟨fun u x y => Sum.elim (fun _ => if y = x then 1 else 0) (fun j => f j y) u, fun z => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v => z (.inl v))]
  · simp [Fintype.prod_sum_type, restrict_to_left_component, multilinear_expansion_multilinear_expansion_and_weighted_bounds_3]; rfl
  · intro a ha
    obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ => by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [boolean_component_weight]), zero_mul, zero_mul]

end entropy_decomposition_determinant.main_implication_framework
